module
public import EFL13.M36Bulk.H09B018
public import EFL13.M36Bulk.H09B019
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T035
public import EFL13.M36Tree.T036
public import EFL13.M36Tree.T037
public import EFL13.M36Tree.T038
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T040
public import EFL13.M36Tree.T042
public import EFL13.M36Tree.T043
public import EFL13.M36Tree.T044
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T047
public import EFL13.M36Tree.T048
public import EFL13.M36Tree.T049
public import EFL13.M36Tree.T051
public import EFL13.M36Tree.T053
public import EFL13.M36Tree.T054
public import EFL13.M36Tree.T056
public import EFL13.M36Tree.T057
@[expose] public section

namespace EFLM36Bulk.D003N198
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g310,[9,5,7,6,8,4,0,1,2,3,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false]] 10 [36,34,21,19,19,16,16,0,0,0] [3,3,0,0,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N198

namespace EFLM36Bulk.D003N199
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T038.g313,[9,6,5,7,8,4,2,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T038.g313,[9,5,6,7,8,4,0,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T037.g310,[9,6,5,7,8,4,2,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T037.g305,[9,5,6,7,8,4,0,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T037.g310,[9,5,6,7,8,4,0,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T053.g436,[9,0,1,2,8,3,4,7,5,6,10,11,12]⟩,⟨EFLM36Tree.T054.g442,[8,0,1,2,9,3,4,5,6,7,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[9,2,0,1,8,3,6,7,5,4,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[9,0,2,1,8,3,5,4,6,7,10,11,12]⟩,⟨EFLM36Tree.T057.g463,[8,0,2,1,9,3,5,4,6,7,10,11,12]⟩,⟨EFLM36Tree.T053.g436,[9,1,0,2,8,3,5,6,4,7,10,11,12]⟩,⟨EFLM36Tree.T054.g442,[8,1,0,2,9,3,6,7,4,5,10,11,12]⟩,⟨EFLM36Tree.T053.g438,[8,0,7,6,9,2,4,5,1,3,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[9,7,1,0,8,4,3,2,5,6,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[9,1,7,0,8,4,5,6,3,2,10,11,12]⟩,⟨EFLM36Tree.T053.g438,[8,7,0,6,9,2,1,3,4,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false]] 10 [36,35,20,18,18,17,17,0,0,0] [3,2,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N199

namespace EFLM36Bulk.D003N200
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T039.g326,[9,5,6,7,8,4,0,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T039.g322,[9,6,5,7,8,4,0,2,1,3,10,11,12]⟩,⟨EFLM36Tree.T039.g322,[9,5,6,7,8,4,0,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[9,2,1,0,8,3,6,7,5,4,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[9,0,1,2,8,3,5,4,6,7,10,11,12]⟩,⟨EFLM36Tree.T057.g463,[8,0,1,2,9,3,5,4,6,7,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[9,1,2,0,8,3,6,5,7,4,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[9,1,0,2,8,3,5,6,4,7,10,11,12]⟩,⟨EFLM36Tree.T057.g463,[8,1,0,2,9,3,5,6,4,7,10,11,12]⟩,⟨EFLM36Tree.T051.g417,[8,1,2,3,9,0,5,6,7,4,10,11,12]⟩,⟨EFLM36Tree.T056.g461,[8,0,1,7,9,2,5,4,6,3,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[8,1,0,7,9,3,5,6,4,2,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[8,0,1,7,9,3,5,4,6,2,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[8,2,1,0,9,4,6,7,5,3,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[8,1,2,0,9,4,6,5,7,3,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false]] 10 [36,35,20,19,18,17,16,0,0,0] [3,2,1,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N200

namespace EFLM36Bulk.D003N201
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g331,[9,0,1,7,8,4,5,6,2,3,10,11,12]⟩,⟨EFLM36Tree.T053.g436,[9,1,2,0,8,3,5,6,4,7,10,11,12]⟩,⟨EFLM36Tree.T054.g442,[8,1,2,0,9,3,6,7,4,5,10,11,12]⟩,⟨EFLM36Tree.T053.g436,[8,1,2,0,9,4,5,6,7,3,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false]] 10 [36,35,20,19,19,16,16,0,0,0] [3,2,1,0,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N201

namespace EFLM36Bulk.D003N202
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g304,[9,5,6,7,8,3,0,1,2,4,10,11,12]⟩,⟨EFLM36Tree.T037.g309,[9,5,6,7,8,3,0,1,2,4,10,11,12]⟩,⟨EFLM36Tree.T053.g438,[8,0,6,7,9,2,4,5,1,3,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[9,7,0,1,8,4,3,2,5,6,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[8,1,7,0,9,3,5,6,2,4,10,11,12]⟩,⟨EFLM36Tree.T056.g461,[8,0,7,1,9,2,5,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[8,0,7,1,9,3,5,4,2,6,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[8,2,0,1,9,4,6,7,5,3,10,11,12]⟩,⟨EFLM36Tree.T053.g436,[8,1,0,2,9,4,5,6,7,3,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false]] 10 [36,35,21,18,18,17,16,0,0,0] [3,2,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N202

namespace EFLM36Bulk.D003N203
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T039.g321,[9,5,6,7,8,2,0,1,3,4,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[9,1,0,7,8,4,5,6,3,2,10,11,12]⟩,⟨EFLM36Tree.T053.g438,[8,7,6,0,9,2,1,3,4,5,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[8,1,0,2,9,4,5,6,7,3,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false]] 10 [36,35,21,19,18,16,16,0,0,0] [3,2,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N203

namespace EFLM36Bulk.D003N204
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g308,[9,6,5,7,8,4,2,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T037.g303,[9,6,5,7,8,4,2,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T036.g296,[9,6,5,7,8,4,2,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T036.g301,[9,6,5,7,8,4,2,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T036.g295,[9,6,5,7,8,4,2,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T047.g386,[9,0,7,1,8,2,4,6,5,3,10,11,12]⟩,⟨EFLM36Tree.T044.g360,[9,6,7,0,8,5,2,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T046.g381,[2,8,7,9,0,6,1,5,3,4,10,11,12]⟩,⟨EFLM36Tree.T047.g390,[9,0,7,1,8,3,4,6,5,2,10,11,12]⟩,⟨EFLM36Tree.T039.g324,[9,0,7,1,8,2,5,6,3,4,10,11,12]⟩,⟨EFLM36Tree.T049.g400,[9,0,7,2,8,5,6,4,3,1,10,11,12]⟩,⟨EFLM36Tree.T040.g327,[9,0,7,1,8,4,5,6,3,2,10,11,12]⟩,⟨EFLM36Tree.T047.g389,[9,0,7,2,8,3,6,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T043.g355,[0,8,7,9,6,4,1,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T049.g403,[9,0,7,1,8,5,4,6,3,2,10,11,12]⟩,⟨EFLM36Tree.T044.g359,[9,6,7,1,8,5,2,3,0,4,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false]] 10 [37,34,20,18,18,17,17,0,0,0] [2,3,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N204

namespace EFLM36Bulk.D003N205
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g303,[9,6,7,5,8,4,2,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T039.g320,[9,6,5,7,8,4,0,2,1,3,10,11,12]⟩,⟨EFLM36Tree.T035.g293,[9,6,7,5,8,1,2,3,4,0,10,11,12]⟩,⟨EFLM36Tree.T048.g394,[9,6,7,1,8,4,2,0,3,5,10,11,12]⟩,⟨EFLM36Tree.T044.g363,[9,6,7,0,8,5,2,3,1,4,10,11,12]⟩,⟨EFLM36Tree.T037.g306,[9,5,7,2,8,3,0,1,4,6,10,11,12]⟩,⟨EFLM36Tree.T048.g392,[9,0,7,1,8,3,4,6,2,5,10,11,12]⟩,⟨EFLM36Tree.T046.g382,[2,8,7,9,0,6,3,1,4,5,10,11,12]⟩,⟨EFLM36Tree.T049.g400,[2,8,7,9,0,6,3,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T042.g350,[9,6,7,0,8,5,2,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T039.g325,[1,8,7,9,0,5,3,2,4,6,10,11,12]⟩,⟨EFLM36Tree.T046.g382,[9,0,7,2,8,5,4,6,3,1,10,11,12]⟩,⟨EFLM36Tree.T040.g327,[1,8,7,9,0,5,3,4,2,6,10,11,12]⟩,⟨EFLM36Tree.T048.g395,[9,6,7,1,8,5,2,0,3,4,10,11,12]⟩,⟨EFLM36Tree.T049.g403,[1,8,7,9,0,5,3,4,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false]] 10 [37,34,20,19,18,17,16,0,0,0] [2,3,1,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N205

namespace EFLM36Bulk.D003N206
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g296,[9,6,7,5,8,4,2,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T043.g356,[9,6,7,0,8,5,2,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T039.g324,[1,8,7,9,0,5,3,4,2,6,10,11,12]⟩,⟨EFLM36Tree.T043.g355,[9,6,7,0,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false]] 10 [37,34,20,19,19,16,16,0,0,0] [2,3,1,0,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N206

namespace EFLM36Bulk.D003N207
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g301,[9,6,7,5,8,4,2,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T035.g293,[9,6,5,7,8,1,2,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T042.g349,[0,8,7,9,6,4,1,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T049.g401,[9,0,7,1,8,3,4,6,2,5,10,11,12]⟩,⟨EFLM36Tree.T042.g350,[0,8,7,9,6,4,3,1,2,5,10,11,12]⟩,⟨EFLM36Tree.T044.g360,[0,8,7,9,6,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T047.g387,[9,0,7,1,8,3,4,6,5,2,10,11,12]⟩,⟨EFLM36Tree.T039.g325,[9,0,7,1,8,4,5,6,3,2,10,11,12]⟩,⟨EFLM36Tree.T047.g390,[1,8,7,9,0,5,3,4,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false]] 10 [37,34,21,18,18,17,16,0,0,0] [2,3,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N207

namespace EFLM36Bulk.D003N208
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g295,[9,6,7,5,8,4,2,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T048.g393,[9,6,7,1,8,3,2,0,5,4,10,11,12]⟩,⟨EFLM36Tree.T047.g386,[1,8,7,9,0,5,3,4,2,6,10,11,12]⟩,⟨EFLM36Tree.T046.g381,[9,0,7,2,8,3,4,6,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] 10 [37,34,21,19,18,16,16,0,0,0] [2,3,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N208

namespace EFLM36Bulk.D003N209
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false]] 10 [37,35,20,18,18,17,16,0,0,0] [2,2,1,1,1,1,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false],[false,false,true,false,false,true,false,false,false],[false,false,true,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false],[false,true,false,false,true,false,false,false,false],[false,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,false,false,false],[true,false,false,false,true,false,false,false,false],[true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N210.done,EFLM36Bulk.D003N211.done,EFLM36Bulk.D003N212.done,EFLM36Bulk.D003N213.done,EFLM36Bulk.D003N214.done,EFLM36Bulk.D003N215.done,EFLM36Bulk.D003N216.done,EFLM36Bulk.D003N217.done,EFLM36Bulk.D003N218.done,EFLM36Bulk.D003N219.done,EFLM36Bulk.D003N220.done,True.intro⟩
end EFLM36Bulk.D003N209
