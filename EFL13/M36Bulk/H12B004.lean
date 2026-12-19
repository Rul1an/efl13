module
public import EFL13.M36Bulk.H11B018
public import EFL13.M36Bulk.H11B019
public import EFL13.M36Census.Batch
@[expose] public section

namespace EFLM36Bulk.D026N002
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false]] 12 [9,5,5,5,5,5,5,5,4,4,0,0] [3,1,1,1,1,1,1,1,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[true,false,false,false,false,false,false,true,true,false,false],[true,true,false,false,false,false,false,true,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D026N003.done,EFLM36Bulk.D026N004.done,EFLM36Bulk.D026N005.done,True.intro⟩
end EFLM36Bulk.D026N002
