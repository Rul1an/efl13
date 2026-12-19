module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T032
public import EFL13.M36Tree.T035
public import EFL13.M36Tree.T037
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T040
public import EFL13.M36Tree.T043
public import EFL13.M36Tree.T044
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T047
public import EFL13.M36Tree.T048
public import EFL13.M36Tree.T049
@[expose] public section

namespace EFLM36Bulk.D003N125
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g288,[6,9,0,7,8,1,2,4,5,3,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,false,false,true,true,false,false,false]] 9 [66,41,40,36,35,33,0,0,0] [3,0,1,1,0,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N125

namespace EFLM36Bulk.D003N126
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g270,[7,9,0,6,8,1,4,3,5,2,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,false,true,false,true,false,false,false]] 9 [66,41,40,37,34,33,0,0,0] [3,0,1,0,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N126

namespace EFLM36Bulk.D003N127
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,false,true,true,false,false,false,false]] 9 [66,41,40,37,35,32,0,0,0] [3,0,1,0,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N127

namespace EFLM36Bulk.D003N128
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g287,[6,0,9,8,7,1,2,5,4,3,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,true,false,false,true,false,false,false]] 9 [66,41,41,36,34,33,0,0,0] [3,0,0,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N128

namespace EFLM36Bulk.D003N129
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,true,false,true,false,false,false,false]] 9 [66,41,41,36,35,32,0,0,0] [3,0,0,1,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N129

namespace EFLM36Bulk.D003N130
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false]] 9 [66,41,41,37,34,32,0,0,0] [3,0,0,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N130

namespace EFLM36Bulk.D003N131
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T047.g389,[7,9,2,0,8,1,5,3,6,4,10,11,12]⟩,⟨EFLM36Tree.T049.g400,[7,9,2,0,8,3,1,5,6,4,10,11,12]⟩,⟨EFLM36Tree.T040.g327,[7,9,1,0,8,3,2,4,5,6,10,11,12]⟩,⟨EFLM36Tree.T039.g324,[7,9,1,0,8,3,4,2,5,6,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[true,false,false,false,true,true,false,false,false]] 9 [67,40,40,36,35,33,0,0,0] [2,1,1,1,0,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N131

namespace EFLM36Bulk.D003N132
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T043.g358,[7,9,1,6,8,0,4,3,5,2,10,11,12]⟩,⟨EFLM36Tree.T044.g363,[7,0,9,8,6,2,1,4,5,3,10,11,12]⟩,⟨EFLM36Tree.T049.g402,[7,9,1,0,8,3,2,4,5,6,10,11,12]⟩,⟨EFLM36Tree.T043.g356,[7,0,9,8,6,2,3,4,5,1,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[true,false,false,true,false,true,false,false,false]] 9 [67,40,40,37,34,33,0,0,0] [2,1,1,0,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N132

namespace EFLM36Bulk.D003N133
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T048.g392,[7,1,9,8,0,4,2,5,3,6,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false]] 9 [67,40,40,37,35,32,0,0,0] [2,1,1,0,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N133

namespace EFLM36Bulk.D003N134
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T044.g363,[7,9,0,6,8,2,1,5,4,3,10,11,12]⟩,⟨EFLM36Tree.T049.g400,[7,2,9,8,0,3,1,6,5,4,10,11,12]⟩,⟨EFLM36Tree.T048.g392,[7,9,1,0,8,4,2,3,5,6,10,11,12]⟩,⟨EFLM36Tree.T037.g306,[7,9,2,5,8,0,4,3,6,1,10,11,12]⟩,⟨EFLM36Tree.T048.g394,[7,9,1,6,8,2,3,4,5,0,10,11,12]⟩,⟨EFLM36Tree.T046.g382,[7,2,9,8,0,3,4,6,5,1,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[true,true,false,false,false,true,false,false,false]] 9 [67,41,40,36,34,33,0,0,0] [2,0,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N134

namespace EFLM36Bulk.D003N135
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g327,[7,1,9,8,0,3,2,5,4,6,10,11,12]⟩,⟨EFLM36Tree.T046.g382,[7,9,2,0,8,4,3,5,6,1,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[true,true,false,false,true,false,false,false,false]] 9 [67,41,40,36,35,32,0,0,0] [2,0,1,1,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N135

namespace EFLM36Bulk.D003N136
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T049.g402,[7,1,9,8,0,3,2,5,4,6,10,11,12]⟩,⟨EFLM36Tree.T048.g394,[7,1,9,8,6,3,2,5,4,0,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false]] 9 [67,41,40,37,34,32,0,0,0] [2,0,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N136
