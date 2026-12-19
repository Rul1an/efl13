module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T148
@[expose] public section

namespace EFLM36Bulk.D006N008
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T148.g1198,[12,2,3,4,7,5,6,8,9,10,0,11,1]⟩,⟨EFLM36Tree.T148.g1198,[12,2,4,3,7,5,6,8,10,9,0,11,1]⟩,⟨EFLM36Tree.T148.g1198,[12,2,4,7,3,5,6,8,10,0,9,11,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,2,3,7,5,6,10,8,9,0,11,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,2,7,3,5,6,10,8,0,9,11,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,7,2,3,5,6,10,0,8,9,11,1]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[false,false,false,false,true,false]] 6 [288,272,264,260,259,256] [1,1,1,1,0,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N008

namespace EFLM36Bulk.D006N009
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T148.g1198,[12,2,3,4,5,7,6,8,9,10,11,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,2,4,3,5,7,6,8,10,9,11,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,2,4,7,5,3,6,8,10,0,11,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,2,3,5,7,6,10,8,9,11,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,2,7,5,3,6,10,8,0,11,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,7,2,5,3,6,10,0,8,11,9,1]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[false,false,false,true,false,false]] 6 [288,272,264,261,258,256] [1,1,1,0,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N009

namespace EFLM36Bulk.D006N010
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T148.g1198,[12,2,3,5,4,7,6,8,9,11,10,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,2,4,5,3,7,6,8,10,11,9,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,2,4,5,7,3,6,8,10,11,0,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,2,5,3,7,6,10,8,11,9,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,2,5,7,3,6,10,8,11,0,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,7,5,2,3,6,10,0,11,8,9,1]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[false,false,true,false,false,false]] 6 [288,272,265,260,258,256] [1,1,0,1,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N010

namespace EFLM36Bulk.D006N011
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T148.g1198,[12,2,5,3,4,7,6,8,11,9,10,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,2,5,4,3,7,6,8,11,10,9,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,2,5,4,7,3,6,8,11,10,0,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,5,2,3,7,6,10,11,8,9,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,5,2,7,3,6,10,11,8,0,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,5,7,2,3,6,10,11,0,8,9,1]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[false,true,false,false,false,false]] 6 [288,273,264,260,258,256] [1,0,1,1,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N011

namespace EFLM36Bulk.D006N012
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T148.g1198,[12,5,2,3,4,7,6,11,8,9,10,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,5,2,4,3,7,6,11,8,10,9,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,5,2,4,7,3,6,11,8,10,0,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,5,4,2,3,7,6,11,10,8,9,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,5,4,2,7,3,6,11,10,8,0,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,5,4,7,2,3,6,11,10,0,8,9,1]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[true,false,false,false,false,false]] 6 [289,272,264,260,258,256] [0,1,1,1,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N012
