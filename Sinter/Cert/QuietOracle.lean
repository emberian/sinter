/- SPDX-License-Identifier: AGPL-3.0-only -/
import ZellicX86.Spec.MemoryEval
import ZellicX86.Spec.Step

namespace Sinter.Cert
open ZellicX86

/-- A total oracle for closed x86 witnesses. No events arrive between instructions. -/
def quietOracle : ZellicX86.Oracle := fun _ r =>
  match r with
  | .undefined w => BitVec.zero w
  | .pick _ => ⟨0, Nat.zero_lt_succ _⟩
  | .between _ => ⟨[], fun _ h => nomatch h⟩
  | .read _ _ => .data [] (Nat.zero_le _)
  | .readFail _ _ => none
  | .write _ _ => .wrote 0 (Nat.zero_le _)
  | .writeRefused _ => none
  | .writeFault _ _ _ => .wrote 0 (Nat.zero_le _)
  | .fileAttrs _ => { noexec := false, append := false, swap := false, writeSealed := false }
  | .place _ => 0#64
  | .memFail _ => none
  | .growFail _ => false
  | .hugeFail _ => false
  | .dataLimitIgnored => false
  | .tsc => 0#64
  | .xinuse req => ⟨req, by simp⟩
  | .randomCount _ => .ok ⟨0, Nat.zero_lt_succ _⟩
  | .randomBytes k => ⟨List.replicate k 0, List.length_replicate⟩
  | .readlink .. => .target []
  | .stat _ => .error ⟨1, by omega⟩
  | .openAt .. => .error ⟨1, by omega⟩
  | .seekPast .. => false
  | .seek .. => .ok ⟨0, by decide⟩
  | .ioctlGet _ _ _ => .error ⟨1, by omega⟩
  | .close _ => none
  | .fdGrow _ => .error ⟨1, by omega⟩
  | .fcntl .. => none
  | .positional .. => false
  | .resumeIds _ => ⟨(0#32, 0#32, 0#32), ⟨by simp; omega, by simp; omega⟩⟩
  | .setRlimit .. => none
  | .queued _ => false
  | .initPkru => ⟨0#32, by decide⟩
  | .clock _ => { sec := 0#64, nsec := ⟨0, by decide⟩ }
  | .rtcAlarm => false
  | .timezone => 0#64
  | .cpuNode _ => ⟨(0#32, 0#32), by simp; omega⟩

end Sinter.Cert
