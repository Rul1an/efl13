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
public import EFL13.M36Tree.T044
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T047
public import EFL13.M36Tree.T048
public import EFL13.M36Tree.T049
public import EFL13.M36Tree.T053
public import EFL13.M36Tree.T054
public import EFL13.M36Tree.T056
public import EFL13.M36Tree.T057
@[expose] public section

namespace EFLM36Bulk.D003N221
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T039.g324,[9,0,1,7,8,2,5,6,3,4,10,11,12]⟩,⟨EFLM36Tree.T049.g400,[9,0,2,7,8,5,6,4,3,1,10,11,12]⟩,⟨EFLM36Tree.T040.g327,[9,0,1,7,8,4,5,6,3,2,10,11,12]⟩,⟨EFLM36Tree.T047.g389,[9,0,2,7,8,3,6,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T046.g382,[9,0,2,7,8,5,6,4,3,1,10,11,12]⟩,⟨EFLM36Tree.T040.g327,[1,8,9,7,0,5,4,3,2,6,10,11,12]⟩,⟨EFLM36Tree.T039.g325,[9,0,1,7,8,4,5,6,3,2,10,11,12]⟩,⟨EFLM36Tree.T047.g390,[1,8,9,7,0,5,3,4,2,6,10,11,12]⟩,⟨EFLM36Tree.T046.g381,[9,0,2,7,8,3,6,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T046.g378,[4,8,7,9,2,0,3,1,5,6,10,11,12]⟩,⟨EFLM36Tree.T037.g307,[2,8,7,9,0,6,4,1,3,5,10,11,12]⟩,⟨EFLM36Tree.T037.g307,[0,8,7,9,2,5,4,1,3,6,10,11,12]⟩,⟨EFLM36Tree.T057.g464,[9,6,5,0,8,3,1,2,4,7,10,11,12]⟩,⟨EFLM36Tree.T048.g396,[2,8,7,9,1,6,3,5,4,0,10,11,12]⟩,⟨EFLM36Tree.T038.g311,[0,8,7,9,1,5,4,2,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g462,[8,1,0,4,9,2,5,6,3,7,10,11,12]⟩,⟨EFLM36Tree.T057.g464,[8,6,5,0,9,4,1,2,3,7,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false]] 10 [37,35,20,19,18,16,16,0,0,0] [2,2,1,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N221

namespace EFLM36Bulk.D003N222
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T043.g355,[0,8,9,7,6,4,1,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T049.g403,[9,0,1,7,8,5,4,6,3,2,10,11,12]⟩,⟨EFLM36Tree.T044.g359,[9,6,1,7,8,5,2,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T048.g395,[9,6,1,7,8,5,2,0,3,4,10,11,12]⟩,⟨EFLM36Tree.T049.g403,[1,8,9,7,0,5,3,4,2,6,10,11,12]⟩,⟨EFLM36Tree.T043.g355,[9,6,0,7,8,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T043.g352,[0,8,7,9,2,4,3,1,5,6,10,11,12]⟩,⟨EFLM36Tree.T043.g352,[0,8,7,9,2,4,1,3,5,6,10,11,12]⟩,⟨EFLM36Tree.T043.g351,[0,8,7,9,2,4,1,5,3,6,10,11,12]⟩,⟨EFLM36Tree.T044.g362,[0,8,7,9,1,4,2,3,5,6,10,11,12]⟩,⟨EFLM36Tree.T044.g361,[0,8,7,9,1,4,5,2,3,6,10,11,12]⟩,⟨EFLM36Tree.T057.g464,[8,6,0,5,9,4,1,2,3,7,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [37,35,21,18,18,16,16,0,0,0] [2,2,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N222

namespace EFLM36Bulk.D003N224
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g309,[9,6,7,5,8,3,2,0,1,4,10,11,12]⟩,⟨EFLM36Tree.T039.g321,[9,6,7,5,8,2,0,1,3,4,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false]] 10 [36,34,22,18,17,17,17,0,0,0] [3,3,0,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N224

namespace EFLM36Bulk.D003N225
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g304,[9,6,7,5,8,3,2,0,4,1,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false]] 10 [36,34,22,19,17,17,16,0,0,0] [3,3,0,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N225

namespace EFLM36Bulk.D003N226
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g309,[9,6,5,7,8,3,2,0,1,4,10,11,12]⟩,⟨EFLM36Tree.T037.g304,[9,6,5,7,8,3,2,0,1,4,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[8,7,1,0,9,3,2,5,6,4,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[8,7,0,1,9,3,2,5,4,6,10,11,12]⟩,⟨EFLM36Tree.T056.g461,[8,7,0,1,9,2,3,5,4,6,10,11,12]⟩,⟨EFLM36Tree.T053.g436,[8,0,1,2,9,4,7,5,6,3,10,11,12]⟩,⟨EFLM36Tree.T053.g438,[8,6,0,7,9,2,1,4,5,3,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[9,0,7,1,8,4,5,3,2,6,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[8,0,2,1,9,4,5,6,7,3,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false]] 10 [36,35,22,18,17,17,16,0,0,0] [3,2,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N226

namespace EFLM36Bulk.D003N227
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T039.g321,[9,6,5,7,8,2,0,1,3,4,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[9,0,1,7,8,4,5,6,3,2,10,11,12]⟩,⟨EFLM36Tree.T053.g438,[8,6,7,0,9,2,1,3,4,5,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[8,0,1,2,9,4,5,6,7,3,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false]] 10 [36,35,22,19,17,16,16,0,0,0] [3,2,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N227

namespace EFLM36Bulk.D003N228
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g300,[9,6,5,7,8,3,2,0,1,4,10,11,12]⟩,⟨EFLM36Tree.T035.g294,[9,6,5,7,8,3,2,0,1,4,10,11,12]⟩,⟨EFLM36Tree.T049.g402,[9,0,7,1,8,4,6,3,2,5,10,11,12]⟩,⟨EFLM36Tree.T043.g356,[0,8,7,9,6,4,1,2,3,5,10,11,12]⟩,⟨EFLM36Tree.T043.g358,[9,6,7,1,8,3,2,0,4,5,10,11,12]⟩,⟨EFLM36Tree.T044.g363,[0,8,7,9,6,4,3,2,1,5,10,11,12]⟩,⟨EFLM36Tree.T048.g393,[1,8,7,9,6,5,4,3,2,0,10,11,12]⟩,⟨EFLM36Tree.T049.g401,[1,8,7,9,0,5,4,3,2,6,10,11,12]⟩,⟨EFLM36Tree.T048.g392,[1,8,7,9,0,5,3,4,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false]] 10 [37,34,22,18,17,17,16,0,0,0] [2,3,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N228

namespace EFLM36Bulk.D003N229
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g294,[9,6,7,5,8,3,2,4,0,1,10,11,12]⟩,⟨EFLM36Tree.T049.g402,[1,8,7,9,0,5,3,2,4,6,10,11,12]⟩,⟨EFLM36Tree.T048.g394,[1,8,7,9,6,5,3,2,4,0,10,11,12]⟩,⟨EFLM36Tree.T042.g349,[9,6,7,0,8,3,2,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false]] 10 [37,34,22,19,17,16,16,0,0,0] [2,3,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N229

namespace EFLM36Bulk.D003N230
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T043.g356,[0,8,9,7,6,4,1,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T049.g402,[9,0,1,7,8,4,6,5,3,2,10,11,12]⟩,⟨EFLM36Tree.T044.g363,[0,8,9,7,6,4,3,5,2,1,10,11,12]⟩,⟨EFLM36Tree.T043.g358,[9,6,1,7,8,3,2,5,0,4,10,11,12]⟩,⟨EFLM36Tree.T048.g393,[1,8,9,7,6,5,4,3,2,0,10,11,12]⟩,⟨EFLM36Tree.T049.g401,[1,8,9,7,0,5,4,3,2,6,10,11,12]⟩,⟨EFLM36Tree.T048.g394,[1,8,9,7,6,5,3,4,2,0,10,11,12]⟩,⟨EFLM36Tree.T049.g402,[1,8,9,7,0,5,3,4,2,6,10,11,12]⟩,⟨EFLM36Tree.T042.g349,[9,6,0,7,8,3,2,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T044.g365,[0,8,7,9,2,4,3,1,5,6,10,11,12]⟩,⟨EFLM36Tree.T044.g364,[0,8,9,7,2,4,5,3,1,6,10,11,12]⟩,⟨EFLM36Tree.T044.g364,[0,8,7,9,2,4,5,1,3,6,10,11,12]⟩,⟨EFLM36Tree.T044.g361,[1,8,9,7,0,5,2,3,4,6,10,11,12]⟩,⟨EFLM36Tree.T044.g361,[1,8,7,9,0,5,2,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T044.g366,[0,8,7,9,1,4,5,2,3,6,10,11,12]⟩,⟨EFLM36Tree.T054.g439,[8,6,0,4,9,2,1,5,3,7,10,11,12]⟩,⟨EFLM36Tree.T048.g396,[1,8,9,7,2,5,3,4,6,0,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false]] 10 [37,35,22,18,17,16,16,0,0,0] [2,2,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N230

namespace EFLM36Bulk.D003N231
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T048.g392,[1,8,9,7,0,5,3,4,2,6,10,11,12]⟩,⟨EFLM36Tree.T048.g396,[1,8,7,9,2,5,3,4,6,0,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false]] 10 [37,35,22,19,16,16,16,0,0,0] [2,2,0,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N231

namespace EFLM36Bulk.D003N233
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g296,[9,5,7,6,8,4,0,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T039.g320,[9,5,7,6,8,4,0,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T036.g296,[9,7,5,6,8,4,2,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T035.g294,[9,5,7,6,8,3,0,1,2,4,10,11,12]⟩,⟨EFLM36Tree.T035.g294,[9,7,5,6,8,3,2,4,0,1,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,false,false,true,true,false,false,false]] 10 [36,32,20,18,18,17,17,0,0,0] [3,4,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N233

namespace EFLM36Bulk.D003N234
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g303,[9,5,7,6,8,4,0,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T037.g303,[9,7,5,6,8,4,0,2,1,3,10,11,12]⟩,⟨EFLM36Tree.T036.g300,[9,5,7,6,8,3,0,1,4,2,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,true,false,true,false,false,false,false]] 10 [36,32,20,19,18,17,16,0,0,0] [3,4,1,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N234
