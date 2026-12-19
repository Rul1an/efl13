module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T037
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T042
public import EFL13.M36Tree.T043
public import EFL13.M36Tree.T044
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T047
public import EFL13.M36Tree.T048
public import EFL13.M36Tree.T049
public import EFL13.M36Tree.T050
public import EFL13.M36Tree.T051
public import EFL13.M36Tree.T052
public import EFL13.M36Tree.T053
public import EFL13.M36Tree.T055
public import EFL13.M36Tree.T056
public import EFL13.M36Tree.T057
@[expose] public section

namespace EFLM36Bulk.D003N168
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g408,[7,9,0,6,8,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false]] 9 [68,41,40,35,32,32,0,0,0] [3,0,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N168

namespace EFLM36Bulk.D003N169
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g412,[6,9,0,7,8,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false]] 9 [68,41,41,34,32,32,0,0,0] [3,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N169

namespace EFLM36Bulk.D003N170
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T052.g428,[8,9,1,5,7,4,3,6,2,0,10,11,12]⟩,⟨EFLM36Tree.T052.g428,[8,9,1,5,7,3,4,6,2,0,10,11,12]⟩,⟨EFLM36Tree.T051.g420,[8,9,1,5,7,0,4,6,2,3,10,11,12]⟩,⟨EFLM36Tree.T053.g435,[8,9,2,7,1,3,4,5,0,6,10,11,12]⟩,⟨EFLM36Tree.T053.g435,[8,9,2,7,1,4,3,5,0,6,10,11,12]⟩,⟨EFLM36Tree.T051.g422,[8,9,2,7,1,0,4,5,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g457,[8,9,1,7,0,2,3,5,4,6,10,11,12]⟩,⟨EFLM36Tree.T056.g455,[0,9,7,2,8,4,5,3,6,1,10,11,12]⟩,⟨EFLM36Tree.T052.g425,[5,9,7,3,8,2,1,0,6,4,10,11,12]⟩,⟨EFLM36Tree.T056.g459,[8,9,2,7,0,4,3,6,1,5,10,11,12]⟩,⟨EFLM36Tree.T055.g450,[8,9,1,7,6,3,4,5,2,0,10,11,12]⟩,⟨EFLM36Tree.T056.g460,[8,9,1,7,0,4,3,5,2,6,10,11,12]⟩,⟨EFLM36Tree.T055.g447,[8,9,1,7,6,2,3,5,4,0,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,false,true,false,false,false,false]] 9 [69,40,40,34,33,32,0,0,0] [2,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N170

namespace EFLM36Bulk.D003N171
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g434,[1,9,7,0,8,5,6,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T057.g470,[0,9,7,1,8,3,6,4,2,5,10,11,12]⟩,⟨EFLM36Tree.T052.g423,[5,9,7,0,8,2,1,4,3,6,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false]] 9 [69,40,40,35,32,32,0,0,0] [2,1,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N171

namespace EFLM36Bulk.D003N172
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g435,[1,9,7,2,8,5,6,0,3,4,10,11,12]⟩,⟨EFLM36Tree.T051.g422,[1,9,7,2,8,5,6,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T056.g458,[7,9,0,5,8,1,2,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g460,[0,9,7,1,8,5,4,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] 9 [69,41,40,34,32,32,0,0,0] [2,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N172

namespace EFLM36Bulk.D003N210
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T047.g386,[9,0,1,7,8,2,4,6,5,3,10,11,12]⟩,⟨EFLM36Tree.T044.g360,[9,6,0,7,8,5,2,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T046.g381,[2,8,9,7,0,6,1,5,3,4,10,11,12]⟩,⟨EFLM36Tree.T047.g390,[9,0,1,7,8,3,4,6,5,2,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,false,false,false,true,true,false,false,false]] 9 [70,40,36,36,35,33,0,0,0] [2,1,1,1,0,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N210

namespace EFLM36Bulk.D003N211
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T048.g394,[9,6,1,7,8,4,2,0,5,3,10,11,12]⟩,⟨EFLM36Tree.T037.g306,[9,5,2,7,8,3,0,1,6,4,10,11,12]⟩,⟨EFLM36Tree.T044.g363,[9,6,0,7,8,5,2,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T046.g382,[2,8,9,7,0,6,3,1,5,4,10,11,12]⟩,⟨EFLM36Tree.T048.g392,[9,0,1,7,8,3,4,6,5,2,10,11,12]⟩,⟨EFLM36Tree.T049.g400,[2,8,9,7,0,6,3,4,5,1,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,false,true,false,false,true,false,false,false]] 9 [70,40,37,36,34,33,0,0,0] [2,1,0,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N211

namespace EFLM36Bulk.D003N212
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T042.g350,[9,6,0,7,8,5,2,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T039.g325,[1,8,9,7,0,5,3,2,4,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,false,true,false,true,false,false,false,false]] 9 [70,40,37,36,35,32,0,0,0] [2,1,0,1,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N212

namespace EFLM36Bulk.D003N213
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T043.g356,[9,6,0,7,8,5,2,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T039.g324,[1,8,9,7,0,5,3,4,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false]] 9 [70,40,37,37,34,32,0,0,0] [2,1,0,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N213

namespace EFLM36Bulk.D003N214
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T042.g349,[0,8,9,7,6,4,1,5,3,2,10,11,12]⟩,⟨EFLM36Tree.T042.g350,[0,8,9,7,6,4,3,1,5,2,10,11,12]⟩,⟨EFLM36Tree.T049.g401,[9,0,1,7,8,3,4,6,5,2,10,11,12]⟩,⟨EFLM36Tree.T044.g360,[0,8,9,7,6,4,2,3,5,1,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,true,false,false,false,true,false,false,false]] 9 [70,41,36,36,34,33,0,0,0] [2,0,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N214

namespace EFLM36Bulk.D003N215
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T047.g387,[9,0,1,7,8,3,4,6,5,2,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,true,false,false,true,false,false,false,false]] 9 [70,41,36,36,35,32,0,0,0] [2,0,1,1,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N215

namespace EFLM36Bulk.D003N216
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T048.g393,[9,6,1,7,8,3,2,0,5,4,10,11,12]⟩,⟨EFLM36Tree.T047.g386,[1,8,9,7,0,5,3,4,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,true,true,false,false,false,false,false,false]] 9 [70,41,37,36,34,32,0,0,0] [2,0,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N216
