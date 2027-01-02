#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run from a Lean environment with the observation modules built.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-$PWD/.lake/build/lib/lean}"
mkdir -p "$out/tests/observations"
for unit in tests/observations/{Producer,Client} tests/Observation{,Crossing,Dispatch,Fanout,Feedback,Finite,Fold,Recurrence,Resume,Array,Branch,Affine,SideInfo,World} \
    tests/Observation{Graph,Flow,Paths,Forward,Recipe,Check,Link,Ownership,Search,Virtual,Narrow,Order,Dictionary,Planner,Audit,Adapter} \
    tests/observations/{Library,Difference,Derived,Consumer,Reuse} \
    tests/Observation{Discharge,Tabling,Abduction,DispatchSearch,Selector,Choices,Factor,Abstract,Parser,Guard,Relink,Spine,Auto,Tuning,Split,Sharing,Prepared,PreparedAuto,Bank,Index,Replace,ConditionalOwner,Residual,Combinations,Lookup,Concat,Runs,Propagation,Project,FoldWorker,Block,Bounded,Bytes,Digits,Period,Reduce,Shape} \
    tests/Open{Resume,Query,Boolean,Frontier,Holes,Pattern,Wake,Network,Evidence,Deadline,Invalidation,Conversion,Family,Transport,SpineBudget} \
    tests/{ObservationStarvation,Arm64FrameBounds,DefuncClosure,MethodProjectionBudget,RefClosure} \
    tests/observations/CallerRetry tests/ObservationCallerRetry \
    tests/{ShellObservation,ObservationCallSharing,SharingAdversary,SlotObservation,ArrayObservation,CLIOptimization,ObservationContext,ObservationConcatHangul,ObservationConcatLoop,FieldOrder} \
    tests/{ProducerSearch,X64CallPreparation} \
    tests/{NativeWindowScan,SlotForward,ObservationExposure,FreshOlean} \
    tests/{SlotForward,ObservationExposure,NativeWindowScan,FreshOlean} \
    tests/Observation{Iterator,Constructors,State,MappedRange,Region} tests/{WorkerRequest,EffectMethods,DominanceRows,LocalCountTest,Backedge,LiteralTables,NarrowLiveness,RawGet,TraversalLoan} \
    tests/Observation{Sort,Unique,Parse,Override,Lowercase} tests/{Contify,OleanView,OwnedWorker,DefuncIndex,SparseRec,SharedBound,NumericLoan,ProjectionSlots} tests/ObservationEta \
    tests/PreparedLayout tests/{BorrowSelector,ProcessCallbacks,StreamObservation,NatRange,CompactResults} tests/observations/{Bins,TilePlan}; do
  lean -DwarningAsError=true -o "$out/$unit.olean" "$unit.lean"
done
lean -DwarningAsError=true --run tests/ReplayFlow.lean
lean -DwarningAsError=true --run tests/ScopedEpoch.lean
lean -DwarningAsError=true --run tests/RegionDemand.lean
lean -DwarningAsError=true --run tests/RegionDemand.lean
lean -DwarningAsError=true --run tests/ReplayBranches.lean
lean -DwarningAsError=true --run tests/SlabWriter.lean
lean -DwarningAsError=true --run tests/AnfArgBounds.lean
lean -DwarningAsError=true --run tests/RematBudget.lean
lean -DwarningAsError=true --run tests/SpecializationBounds.lean
lean -DwarningAsError=true --run tests/StreamWf.lean
mkdir -p "$out/tools"
lean -DwarningAsError=true -o "$out/tools/ObservationPriority.olean" tools/ObservationPriority.lean
lean -DwarningAsError=true tests/ObservationPriority.lean
echo 'PASS observation contracts, planner, audit, dispatch, feedback, history, fusion and tile plans'
