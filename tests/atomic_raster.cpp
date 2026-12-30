// SPDX-License-Identifier: AGPL-3.0-only
// Vulkan 1.3 differential test. Build the three .comp files with glslc -O
// --target-env=vulkan1.3, then run this executable from the Sinter root.
#include <vulkan/vulkan.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <vector>

#define VK(expr) do { VkResult rc = (expr); if (rc != VK_SUCCESS) { \
    fprintf(stderr, "%s returned %d\n", #expr, rc); abort(); } } while (0)

using Word = uint32_t;
using Cmd = std::array<Word,8>;
static VkPhysicalDevice gpu;
static VkDevice device;
static VkQueue queue;
static VkCommandPool pool;
static VkDescriptorSetLayout setLayout;
static VkPipelineLayout layout;
static VkPipeline allocPipe, finePipe, referencePipe;

struct Buffer {
    VkBuffer buffer;
    VkDeviceMemory memory;
    Word *words;
    VkDeviceSize bytes;
    explicit Buffer(size_t count) : bytes(4 * count) {
        VkBufferCreateInfo b{VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO};
        b.size = bytes;
        b.usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT;
        VK(vkCreateBuffer(device, &b, nullptr, &buffer));
        VkMemoryRequirements req;
        vkGetBufferMemoryRequirements(device, buffer, &req);
        VkPhysicalDeviceMemoryProperties mem;
        vkGetPhysicalDeviceMemoryProperties(gpu, &mem);
        VkMemoryAllocateInfo a{VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO};
        a.allocationSize = req.size;
        const auto flags = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
        Word i = 0;
        while (i < mem.memoryTypeCount && (!(req.memoryTypeBits & (1u << i)) ||
               (mem.memoryTypes[i].propertyFlags & flags) != flags)) ++i;
        assert(i < mem.memoryTypeCount);
        a.memoryTypeIndex = i;
        VK(vkAllocateMemory(device, &a, nullptr, &memory));
        VK(vkBindBufferMemory(device, buffer, memory, 0));
        void *mapped;
        VK(vkMapMemory(device, memory, 0, bytes, 0, &mapped));
        words = static_cast<Word *>(mapped);
        std::fill_n(words, count, 0xbad0bad0u);
    }
    ~Buffer() {
        vkUnmapMemory(device, memory);
        vkDestroyBuffer(device, buffer, nullptr);
        vkFreeMemory(device, memory, nullptr);
    }
};

static VkPipeline pipeline(const char *path) {
    std::ifstream file(path, std::ios::binary | std::ios::ate);
    assert(file && file.tellg() > 0);
    std::vector<Word> code(size_t(file.tellg()) / 4);
    file.seekg(0);
    file.read(reinterpret_cast<char *>(code.data()), code.size() * 4);
    VkShaderModuleCreateInfo m{VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO};
    m.codeSize = code.size()*4;
    m.pCode = code.data();
    VkShaderModule mod;
    VK(vkCreateShaderModule(device, &m, nullptr, &mod));
    VkComputePipelineCreateInfo p{VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO};
    p.stage = {VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO};
    p.stage.stage = VK_SHADER_STAGE_COMPUTE_BIT;
    p.stage.module = mod;
    p.stage.pName = "main";
    p.layout = layout;
    VkPipeline result;
    VK(vkCreateComputePipelines(device, VK_NULL_HANDLE, 1, &p, nullptr, &result));
    vkDestroyShaderModule(device, mod, nullptr);
    return result;
}

static void check(Word w, Word h, Word chrome, const std::vector<Cmd>& tape) {
    const Word n = tape.size(), cols = (w+15)/16, tiles = cols*((h+15)/16);
    // Independent oracle. Enumerate tiles and intersect pixel intervals.
    std::vector<std::vector<std::array<Word,2>>> expected(tiles);
    Word hits = 0;
    for (Word t=0; t<tiles; ++t) {
        Word clip = n, x = t%cols*16, y = t/cols*16;
        for (Word c=0; c<n; ++c) {
            const auto& d = tape[c];
            if (d[0] == 3) { clip = c; continue; }
            const auto& r = tape[clip == n ? c : clip];
            if (std::max({x,d[1],r[1]}) < std::min({w,x+16,d[3],r[3]}) &&
                std::max({y,chrome,d[2],r[2]}) < std::min({h,y+16,d[4],r[4]})) {
                expected[t].push_back({c,clip});
                ++hits;
            }
        }
    }
    Buffer scene(64 + std::max(1u,8*n)), bins(2*(tiles+hits));
    Buffer pixels(64*((w*h+63)/64)), oracle(64*((w*h+63)/64));
    std::fill_n(scene.words,64,0u);
    if (n) std::memcpy(scene.words+64,tape.data(),n*32);
    VkDescriptorPoolSize size{VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,9};
    VkDescriptorPoolCreateInfo dp{VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO};
    dp.maxSets=3; dp.poolSizeCount=1; dp.pPoolSizes=&size;
    VkDescriptorPool sets;
    VK(vkCreateDescriptorPool(device,&dp,nullptr,&sets));
    VkCommandBufferAllocateInfo ca{VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO};
    ca.commandPool=pool; ca.commandBufferCount=1;
    VkCommandBuffer cb;
    VK(vkAllocateCommandBuffers(device,&ca,&cb));
    VkCommandBufferBeginInfo begin{VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};
    VK(vkBeginCommandBuffer(cb,&begin));
    Word push[] = {w*h,w,chrome,0x00112233,0xff123456,n};
    auto dispatch = [&](VkPipeline pipe, Buffer& second, Buffer& third, Word gx) {
        VkDescriptorSetAllocateInfo da{VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO};
        da.descriptorPool=sets; da.descriptorSetCount=1; da.pSetLayouts=&setLayout;
        VkDescriptorSet set;
        VK(vkAllocateDescriptorSets(device,&da,&set));
        VkDescriptorBufferInfo views[] = {{scene.buffer,256,scene.bytes-256},
            {second.buffer,0,second.bytes},{third.buffer,0,&third==&scene?4:third.bytes}};
        for (Word i=0; i<3; ++i) {
            VkWriteDescriptorSet write{VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET};
            write.dstSet=set; write.dstBinding=i; write.descriptorCount=1;
            write.descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER; write.pBufferInfo=&views[i];
            vkUpdateDescriptorSets(device,1,&write,0,nullptr);
        }
        vkCmdBindPipeline(cb,VK_PIPELINE_BIND_POINT_COMPUTE,pipe);
        vkCmdBindDescriptorSets(cb,VK_PIPELINE_BIND_POINT_COMPUTE,layout,0,1,&set,0,nullptr);
        vkCmdPushConstants(cb,layout,VK_SHADER_STAGE_COMPUTE_BIT,0,sizeof(push),push);
        vkCmdDispatch(cb,gx,1,1);
    };
    auto publish = [&](Buffer& out,bool host) {
        VkBufferMemoryBarrier2 b{VK_STRUCTURE_TYPE_BUFFER_MEMORY_BARRIER_2};
        b.srcStageMask=VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT;
        b.srcAccessMask=VK_ACCESS_2_SHADER_STORAGE_WRITE_BIT;
        b.dstStageMask=host?VK_PIPELINE_STAGE_2_HOST_BIT:VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT;
        b.dstAccessMask=host?VK_ACCESS_2_HOST_READ_BIT:VK_ACCESS_2_SHADER_STORAGE_READ_BIT;
        b.srcQueueFamilyIndex=b.dstQueueFamilyIndex=VK_QUEUE_FAMILY_IGNORED;
        b.buffer=out.buffer; b.size=out.bytes;
        VkDependencyInfo dep{VK_STRUCTURE_TYPE_DEPENDENCY_INFO};
        dep.bufferMemoryBarrierCount=1; dep.pBufferMemoryBarriers=&b;
        vkCmdPipelineBarrier2(cb,&dep);
    };
    dispatch(allocPipe,bins,scene,1);
    publish(bins,false);
    dispatch(finePipe,bins,pixels,(w*h+63)/64);
    publish(pixels,true);
    // Test-only readbacks and full-tape oracle.
    publish(scene,true);
    publish(bins,true);
    dispatch(referencePipe,oracle,scene,(w*h+63)/64);
    publish(oracle,true);
    VK(vkEndCommandBuffer(cb));
    VkSemaphoreTypeCreateInfo type{VK_STRUCTURE_TYPE_SEMAPHORE_TYPE_CREATE_INFO};
    type.semaphoreType=VK_SEMAPHORE_TYPE_TIMELINE;
    VkSemaphoreCreateInfo sc{VK_STRUCTURE_TYPE_SEMAPHORE_CREATE_INFO,&type};
    VkSemaphore sem;
    VK(vkCreateSemaphore(device,&sc,nullptr,&sem));
    VkCommandBufferSubmitInfo cmd{VK_STRUCTURE_TYPE_COMMAND_BUFFER_SUBMIT_INFO};
    cmd.commandBuffer=cb;
    VkSemaphoreSubmitInfo signal{VK_STRUCTURE_TYPE_SEMAPHORE_SUBMIT_INFO};
    signal.semaphore=sem; signal.value=1; signal.stageMask=VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT;
    VkSubmitInfo2 submit{VK_STRUCTURE_TYPE_SUBMIT_INFO_2};
    submit.commandBufferInfoCount=1; submit.pCommandBufferInfos=&cmd;
    submit.signalSemaphoreInfoCount=1; submit.pSignalSemaphoreInfos=&signal;
    VK(vkQueueSubmit2(queue,1,&submit,VK_NULL_HANDLE));
    VkSemaphoreWaitInfo wait{VK_STRUCTURE_TYPE_SEMAPHORE_WAIT_INFO};
    wait.semaphoreCount=1; wait.pSemaphores=&sem; wait.pValues=&signal.value;
    VK(vkWaitSemaphores(device,&wait,UINT64_MAX));
    assert(scene.words[0] == hits);
    std::vector<Word> seen(hits);
    for (Word t=0; t<tiles; ++t) {
        Word base=bins.words[t*2], count=bins.words[t*2+1];
        assert(count == expected[t].size() && base <= hits && count <= hits-base);
        for (Word j=0; j<count; ++j) {
            assert(!seen[base+j]++);
            for (Word b=0; b<2; ++b)
                assert(bins.words[2*(tiles+base+j)+b] == expected[t][j][b]);
        }
    }
    for (Word i=0; i<w*h; ++i) {
        assert(pixels.words[i] == oracle.words[i]);
        if (i/w < chrome) assert(pixels.words[i] == 0xff112233);
    }
    for (Word i=w*h; i<pixels.bytes/4; ++i) assert(pixels.words[i] == 0xbad0bad0);
    printf("%ux%u, %u commands, %u tiles, %u entries OK\n",w,h,n,tiles,hits);
    vkDestroySemaphore(device,sem,nullptr);
    vkFreeCommandBuffers(device,pool,1,&cb);
    vkDestroyDescriptorPool(device,sets,nullptr);
}

int main() {
    VkApplicationInfo app{VK_STRUCTURE_TYPE_APPLICATION_INFO};
    app.apiVersion=VK_API_VERSION_1_3;
    VkInstanceCreateInfo ic{VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO};
    ic.pApplicationInfo=&app;
    VkInstance instance;
    VK(vkCreateInstance(&ic,nullptr,&instance));
    Word n=0;
    VK(vkEnumeratePhysicalDevices(instance,&n,nullptr));
    assert(n);
    std::vector<VkPhysicalDevice> devices(n);
    VK(vkEnumeratePhysicalDevices(instance,&n,devices.data()));
    gpu=devices.front();
    VkPhysicalDeviceProperties props;
    vkGetPhysicalDeviceProperties(gpu,&props);
    puts(props.deviceName);
    vkGetPhysicalDeviceQueueFamilyProperties(gpu,&n,nullptr);
    std::vector<VkQueueFamilyProperties> families(n);
    vkGetPhysicalDeviceQueueFamilyProperties(gpu,&n,families.data());
    Word family=0;
    while (family<n && !(families[family].queueFlags & VK_QUEUE_COMPUTE_BIT)) ++family;
    assert(family<n);
    float priority=1;
    VkDeviceQueueCreateInfo q{VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO};
    q.queueFamilyIndex=family; q.queueCount=1; q.pQueuePriorities=&priority;
    VkPhysicalDeviceVulkan13Features sync{VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES};
    sync.synchronization2=VK_TRUE; sync.maintenance4=VK_TRUE;
    VkPhysicalDeviceVulkan12Features time{VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_2_FEATURES,&sync};
    time.timelineSemaphore=VK_TRUE;
    VkDeviceCreateInfo dc{VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO,&time};
    dc.queueCreateInfoCount=1; dc.pQueueCreateInfos=&q;
    VK(vkCreateDevice(gpu,&dc,nullptr,&device));
    vkGetDeviceQueue(device,family,0,&queue);
    VkCommandPoolCreateInfo cp{VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO};
    cp.queueFamilyIndex=family;
    VK(vkCreateCommandPool(device,&cp,nullptr,&pool));
    VkDescriptorSetLayoutBinding bindings[3];
    for (Word i=0; i<3; ++i)
        bindings[i]={i,VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,1,VK_SHADER_STAGE_COMPUTE_BIT,nullptr};
    VkDescriptorSetLayoutCreateInfo sl{VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO};
    sl.bindingCount=3; sl.pBindings=bindings;
    VK(vkCreateDescriptorSetLayout(device,&sl,nullptr,&setLayout));
    VkPushConstantRange range{VK_SHADER_STAGE_COMPUTE_BIT,0,24};
    VkPipelineLayoutCreateInfo pl{VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO};
    pl.setLayoutCount=1; pl.pSetLayouts=&setLayout;
    pl.pushConstantRangeCount=1; pl.pPushConstantRanges=&range;
    VK(vkCreatePipelineLayout(device,&pl,nullptr,&layout));
    allocPipe=pipeline("shaders/sinter_tile_bin_count_alloc.spv");
    finePipe=pipeline("shaders/sinter_tile_fine_raster.spv");
    referencePipe=pipeline("shaders/sinter_tile_reference.spv");
    check(1,1,0,{});
    check(17,19,22,{{1,0,0,17,19,0xdeadbeef}});
    check(47,33,3,{{1,0,0,~0u,~0u,0xff009999},{3,7,1,23,25},{4,3,2,39,33,0x8700ff00},
        {3,44,0,12,19},{1,0,0,47,33,0x1234},{3,13,3,~0u,~0u},
        {2,16,15,44,35,0xff123abc,6},{5,12,0,39,32,0xffffffff,0,0xaa55aa55}});
    std::vector<Cmd> dense;
    for (Word i=0; i<1025; ++i) dense.push_back({4,0,0,16,16,0x80402010u+i});
    check(16,16,0,dense);
    check(1057,33,1,{{1,0,0,1057,33,0xff338877},{4,13,13,1031,29,0x87ee1099},
                      {2,1030,19,1028,32,0xffffffff},{5,1041,0,~0u,~0u,0xffffffff,0,0x55aa55aa}});
    for (auto p : {allocPipe,finePipe,referencePipe}) vkDestroyPipeline(device,p,nullptr);
    vkDestroyPipelineLayout(device,layout,nullptr);
    vkDestroyDescriptorSetLayout(device,setLayout,nullptr);
    vkDestroyCommandPool(device,pool,nullptr);
    vkDestroyDevice(device,nullptr);
    vkDestroyInstance(instance,nullptr);
}
