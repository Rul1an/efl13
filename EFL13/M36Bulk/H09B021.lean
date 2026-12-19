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
public import EFL13.M36Tree.T051
public import EFL13.M36Tree.T052
public import EFL13.M36Tree.T053
public import EFL13.M36Tree.T056
public import EFL13.M36Tree.T057
@[expose] public section

namespace EFLM36Bulk.D003N265
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g435,[7,1,9,2,8,0,5,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g422,[7,1,9,2,8,3,5,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T056.g460,[7,0,9,1,8,2,5,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g458,[0,7,9,5,8,4,1,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false]] 9 [67,40,37,36,32,32,0,0,0] [2,1,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N265

namespace EFLM36Bulk.D003N266
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g434,[7,1,9,0,8,4,5,6,2,3,10,11,12]⟩,⟨EFLM36Tree.T057.g470,[7,0,9,1,8,4,3,6,2,5,10,11,12]⟩,⟨EFLM36Tree.T052.g423,[7,5,9,0,8,4,2,1,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] 9 [67,41,36,36,32,32,0,0,0] [2,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N266

namespace EFLM36Bulk.D003N277
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g287,[0,9,6,8,7,5,4,1,2,3,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,false,true,true,true,false,false,false]] 9 [68,40,36,35,35,33,0,0,0] [3,1,1,0,0,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N277

namespace EFLM36Bulk.D003N278
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g288,[9,0,6,7,8,4,5,1,2,3,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,true,true,false,true,false,false,false]] 9 [68,40,37,35,34,33,0,0,0] [3,1,0,0,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N278

namespace EFLM36Bulk.D003N279
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,true,true,true,false,false,false,false]] 9 [68,40,37,35,35,32,0,0,0] [3,1,0,0,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N279

namespace EFLM36Bulk.D003N280
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g270,[9,0,7,6,8,3,5,1,4,2,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,true,false,true,false,true,false,false,false]] 9 [68,41,36,35,34,33,0,0,0] [3,0,1,0,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N280

namespace EFLM36Bulk.D003N281
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,true,false,true,true,false,false,false,false]] 9 [68,41,36,35,35,32,0,0,0] [3,0,1,0,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N281

namespace EFLM36Bulk.D003N282
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g287,[9,0,6,7,8,4,5,1,2,3,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,true,true,false,false,true,false,false,false]] 9 [68,41,37,34,34,33,0,0,0] [3,0,0,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N282

namespace EFLM36Bulk.D003N283
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,true,true,true,false,false,false,false,false]] 9 [68,41,37,35,34,32,0,0,0] [3,0,0,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N283

namespace EFLM36Bulk.D003N284
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g306,[9,2,7,5,8,3,6,0,4,1,10,11,12]⟩,⟨EFLM36Tree.T044.g363,[9,0,7,6,8,5,4,2,1,3,10,11,12]⟩,⟨EFLM36Tree.T048.g394,[9,1,7,6,8,4,5,2,3,0,10,11,12]⟩,⟨EFLM36Tree.T049.g400,[2,9,7,8,0,6,5,3,1,4,10,11,12]⟩,⟨EFLM36Tree.T046.g382,[2,9,7,8,0,6,5,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T048.g392,[9,1,7,0,8,3,5,4,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[true,false,false,true,false,true,false,false,false]] 9 [69,40,36,35,34,33,0,0,0] [2,1,1,0,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N284

namespace EFLM36Bulk.D003N285
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T043.g356,[9,0,7,6,8,5,4,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T039.g324,[1,9,7,8,0,5,2,3,4,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[true,false,false,true,true,false,false,false,false]] 9 [69,40,36,35,35,32,0,0,0] [2,1,1,0,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N285

namespace EFLM36Bulk.D003N286
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T049.g400,[9,2,7,0,8,5,6,3,1,4,10,11,12]⟩,⟨EFLM36Tree.T039.g324,[9,1,7,0,8,2,5,3,4,6,10,11,12]⟩,⟨EFLM36Tree.T047.g389,[9,2,7,0,8,3,6,1,5,4,10,11,12]⟩,⟨EFLM36Tree.T040.g327,[9,1,7,0,8,4,5,3,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[true,false,true,false,false,true,false,false,false]] 9 [69,40,37,34,34,33,0,0,0] [2,1,0,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N286
