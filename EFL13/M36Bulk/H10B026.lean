module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T035
public import EFL13.M36Tree.T036
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T050
public import EFL13.M36Tree.T051
public import EFL13.M36Tree.T053
public import EFL13.M36Tree.T054
public import EFL13.M36Tree.T055
@[expose] public section

namespace EFLM36Bulk.D003N042
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g412,[8,9,0,6,7,4,1,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T051.g415,[8,9,0,7,6,4,3,5,2,1,10,11,12]⟩,⟨EFLM36Tree.T050.g413,[8,9,0,7,6,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T051.g415,[8,9,0,6,7,4,3,5,2,1,10,11,12]⟩,⟨EFLM36Tree.T051.g416,[8,9,1,6,7,5,2,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T050.g413,[8,9,0,6,7,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[8,9,5,7,1,2,3,4,0,6,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[8,9,5,7,1,2,4,3,0,6,10,11,12]⟩,⟨EFLM36Tree.T051.g421,[8,9,5,7,1,2,0,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T054.g444,[8,9,7,0,4,3,1,2,5,6,10,11,12]⟩,⟨EFLM36Tree.T055.g453,[8,9,5,7,0,1,4,3,2,6,10,11,12]⟩,⟨EFLM36Tree.T055.g453,[8,9,5,0,7,1,4,3,2,6,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [35,35,21,20,20,16,16,0,0,0] [2,2,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N042

namespace EFLM36Bulk.D003N048
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,false,false,false,true,true,true,false,false,false]] 10 [34,32,20,20,19,19,17,0,0,0] [3,4,1,1,0,0,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N048

namespace EFLM36Bulk.D003N049
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,false,true,false,true,false,true,false,false,false]] 10 [34,32,21,20,19,18,17,0,0,0] [3,4,0,1,0,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N049

namespace EFLM36Bulk.D003N050
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,false,true,false,true,true,false,false,false,false]] 10 [34,32,21,20,19,19,16,0,0,0] [3,4,0,1,0,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N050

namespace EFLM36Bulk.D003N051
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,false,true,true,false,false,true,false,false,false]] 10 [34,32,21,21,18,18,17,0,0,0] [3,4,0,0,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N051

namespace EFLM36Bulk.D003N052
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false]] 10 [34,32,21,21,19,18,16,0,0,0] [3,4,0,0,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N052

namespace EFLM36Bulk.D003N053
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g292,[9,6,7,8,5,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T039.g319,[5,8,7,6,9,0,1,3,4,2,10,11,12]⟩,⟨EFLM36Tree.T036.g302,[9,7,6,5,8,1,4,2,0,3,10,11,12]⟩,⟨EFLM36Tree.T035.g292,[9,7,6,5,8,0,1,2,4,3,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,false,false,true,false,true,false,false,false]] 10 [34,33,20,20,19,18,17,0,0,0] [3,3,1,1,0,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N053

namespace EFLM36Bulk.D003N054
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g292,[7,9,5,6,8,2,4,0,1,3,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,false,false,true,true,false,false,false,false]] 10 [34,33,20,20,19,19,16,0,0,0] [3,3,1,1,0,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N054

namespace EFLM36Bulk.D003N055
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g302,[5,8,7,6,9,0,1,3,4,2,10,11,12]⟩,⟨EFLM36Tree.T036.g298,[5,8,7,6,9,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T035.g292,[6,9,8,7,5,3,2,0,1,4,10,11,12]⟩,⟨EFLM36Tree.T036.g297,[8,5,6,7,9,2,4,0,1,3,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,true,false,false,false,true,false,false,false]] 10 [34,33,21,20,18,18,17,0,0,0] [3,3,0,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N055

namespace EFLM36Bulk.D003N056
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g297,[5,8,7,6,9,0,1,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T036.g302,[7,9,5,6,8,0,2,1,4,3,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,true,false,true,false,false,false,false,false]] 10 [34,33,21,20,19,18,16,0,0,0] [3,3,0,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N056

namespace EFLM36Bulk.D003N057
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g298,[8,5,6,7,9,2,3,0,1,4,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false]] 10 [34,33,21,21,18,18,16,0,0,0] [3,3,0,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N057

namespace EFLM36Bulk.D003N058
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T039.g321,[8,5,6,9,7,3,4,0,1,2,10,11,12]⟩,⟨EFLM36Tree.T039.g321,[8,6,5,9,7,3,4,0,2,1,10,11,12]⟩,⟨EFLM36Tree.T039.g326,[8,5,6,9,7,4,3,0,1,2,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[true,false,false,false,true,false,true,false,false,false]] 10 [35,32,20,20,19,18,17,0,0,0] [2,4,1,1,0,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N058
