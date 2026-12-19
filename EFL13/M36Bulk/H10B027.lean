module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T035
public import EFL13.M36Tree.T036
public import EFL13.M36Tree.T037
public import EFL13.M36Tree.T038
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T040
public import EFL13.M36Tree.T042
public import EFL13.M36Tree.T043
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T048
public import EFL13.M36Tree.T049
@[expose] public section

namespace EFLM36Bulk.D003N059
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g331,[8,0,1,9,7,2,3,5,6,4,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[true,false,false,false,true,true,false,false,false,false]] 10 [35,32,20,20,19,19,16,0,0,0] [2,4,1,1,0,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N059

namespace EFLM36Bulk.D003N060
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g309,[8,5,6,9,7,2,4,0,1,3,10,11,12]⟩,⟨EFLM36Tree.T037.g304,[8,6,5,9,7,1,4,3,2,0,10,11,12]⟩,⟨EFLM36Tree.T038.g313,[8,5,6,9,7,3,4,0,1,2,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[true,false,true,false,false,false,true,false,false,false]] 10 [35,32,21,20,18,18,17,0,0,0] [2,4,0,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N060

namespace EFLM36Bulk.D003N061
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T039.g322,[8,5,6,9,7,2,3,0,1,4,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[true,false,true,false,true,false,false,false,false,false]] 10 [35,32,21,20,19,18,16,0,0,0] [2,4,0,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N061

namespace EFLM36Bulk.D003N062
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g310,[8,5,6,9,7,2,3,0,1,4,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] 10 [35,32,21,21,18,18,16,0,0,0] [2,4,0,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N062

namespace EFLM36Bulk.D003N063
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g309,[5,8,9,6,7,0,1,2,4,3,10,11,12]⟩,⟨EFLM36Tree.T037.g310,[5,8,9,6,7,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T039.g321,[5,8,9,6,7,0,1,3,4,2,10,11,12]⟩,⟨EFLM36Tree.T039.g322,[5,8,9,6,7,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T040.g331,[0,8,9,1,7,5,6,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T043.g355,[8,6,0,9,7,1,5,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T048.g395,[6,8,9,1,7,2,0,3,4,5,10,11,12]⟩,⟨EFLM36Tree.T043.g355,[6,8,9,0,7,2,3,1,5,4,10,11,12]⟩,⟨EFLM36Tree.T042.g349,[8,6,0,9,7,1,5,3,2,4,10,11,12]⟩,⟨EFLM36Tree.T048.g393,[6,8,9,1,7,2,0,5,4,3,10,11,12]⟩,⟨EFLM36Tree.T048.g394,[6,8,9,1,7,2,0,5,3,4,10,11,12]⟩,⟨EFLM36Tree.T043.g356,[6,8,9,0,7,2,3,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T039.g325,[0,8,9,1,7,5,6,3,2,4,10,11,12]⟩,⟨EFLM36Tree.T039.g324,[0,8,9,1,7,5,6,3,4,2,10,11,12]⟩,⟨EFLM36Tree.T046.g381,[0,8,9,2,7,6,4,1,5,3,10,11,12]⟩,⟨EFLM36Tree.T046.g382,[0,8,9,2,7,6,4,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[true,true,false,false,false,false,true,false,false,false]] 10 [35,33,20,20,18,18,17,0,0,0] [2,3,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N063

namespace EFLM36Bulk.D003N064
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T038.g313,[5,8,9,6,7,0,1,4,3,2,10,11,12]⟩,⟨EFLM36Tree.T039.g326,[5,8,9,6,7,0,1,4,3,2,10,11,12]⟩,⟨EFLM36Tree.T046.g381,[8,0,2,9,7,1,5,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T039.g325,[8,0,1,9,7,3,2,5,6,4,10,11,12]⟩,⟨EFLM36Tree.T046.g382,[8,0,2,9,7,3,1,6,4,5,10,11,12]⟩,⟨EFLM36Tree.T039.g324,[8,0,1,9,7,3,4,5,6,2,10,11,12]⟩,⟨EFLM36Tree.T048.g392,[0,8,9,1,7,4,6,3,5,2,10,11,12]⟩,⟨EFLM36Tree.T040.g327,[0,8,9,1,7,5,6,4,3,2,10,11,12]⟩,⟨EFLM36Tree.T040.g327,[8,0,1,9,7,4,3,5,6,2,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[true,true,false,false,true,false,false,false,false,false]] 10 [35,33,20,20,19,18,16,0,0,0] [2,3,1,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N064

namespace EFLM36Bulk.D003N065
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g304,[6,8,9,5,7,3,2,1,4,0,10,11,12]⟩,⟨EFLM36Tree.T039.g321,[6,8,9,5,7,2,0,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T048.g393,[8,6,1,9,7,5,4,2,0,3,10,11,12]⟩,⟨EFLM36Tree.T043.g356,[8,6,0,9,7,4,1,2,3,5,10,11,12]⟩,⟨EFLM36Tree.T042.g349,[6,8,9,0,7,3,2,1,5,4,10,11,12]⟩,⟨EFLM36Tree.T048.g394,[8,6,1,9,7,5,3,2,0,4,10,11,12]⟩,⟨EFLM36Tree.T049.g402,[0,8,9,1,7,4,6,5,3,2,10,11,12]⟩,⟨EFLM36Tree.T049.g402,[8,0,1,9,7,5,3,4,6,2,10,11,12]⟩,⟨EFLM36Tree.T048.g392,[8,0,1,9,7,5,3,4,6,2,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [35,33,21,20,18,18,16,0,0,0] [2,3,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N065

namespace EFLM36Bulk.D003N067
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false]] 10 [34,32,22,20,19,17,17,0,0,0] [3,4,0,1,0,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N067

namespace EFLM36Bulk.D003N068
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false]] 10 [34,32,22,21,18,17,17,0,0,0] [3,4,0,0,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N068

namespace EFLM36Bulk.D003N069
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false]] 10 [34,32,22,21,19,17,16,0,0,0] [3,4,0,0,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N069

namespace EFLM36Bulk.D003N070
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g292,[6,8,9,5,7,3,2,4,0,1,10,11,12]⟩,⟨EFLM36Tree.T036.g297,[8,6,5,9,7,2,4,3,1,0,10,11,12]⟩,⟨EFLM36Tree.T036.g302,[5,7,8,9,6,0,1,2,4,3,10,11,12]⟩,⟨EFLM36Tree.T036.g298,[5,7,8,9,6,0,1,4,2,3,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false]] 10 [34,33,22,20,18,17,17,0,0,0] [3,3,0,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N070

namespace EFLM36Bulk.D003N071
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g302,[7,5,9,8,6,0,2,1,4,3,10,11,12]⟩,⟨EFLM36Tree.T036.g297,[5,7,8,9,6,0,1,4,2,3,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false]] 10 [34,33,22,20,19,17,16,0,0,0] [3,3,0,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N071
