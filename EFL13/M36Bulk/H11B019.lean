module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T059
public import EFL13.M36Tree.T063
@[expose] public section

namespace EFLM36Bulk.D026N005
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T059.g482,[10,9,4,5,6,0,2,3,1,7,8,11,12]⟩,⟨EFLM36Tree.T059.g482,[10,9,4,5,6,0,2,1,3,7,8,11,12]⟩,⟨EFLM36Tree.T063.g519,[10,9,3,4,5,2,6,1,7,8,0,11,12]⟩,⟨EFLM36Tree.T059.g482,[10,9,4,5,6,0,1,2,3,7,8,11,12]⟩,⟨EFLM36Tree.T063.g519,[10,9,3,4,5,2,1,7,6,8,0,11,12]⟩,⟨EFLM36Tree.T063.g519,[10,9,3,4,5,1,7,2,6,8,0,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [11,11,11,10,10,10,10,8,8,0,0] [0,0,0,1,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D026N005
