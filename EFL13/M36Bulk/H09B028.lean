module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T050
public import EFL13.M36Tree.T051
public import EFL13.M36Tree.T052
public import EFL13.M36Tree.T053
public import EFL13.M36Tree.T054
public import EFL13.M36Tree.T055
public import EFL13.M36Tree.T056
public import EFL13.M36Tree.T057
@[expose] public section

namespace EFLM36Bulk.D003N414
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g412,[9,0,6,7,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false]] 9 [72,36,35,35,32,32,0,0,0] [3,1,0,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N414

namespace EFLM36Bulk.D003N415
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g409,[9,0,7,6,8,4,3,1,2,5,10,11,12]⟩,⟨EFLM36Tree.T050.g414,[9,0,6,7,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false]] 9 [72,37,34,34,33,32,0,0,0] [3,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N415

namespace EFLM36Bulk.D003N416
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g408,[9,0,7,6,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false]] 9 [72,37,35,34,32,32,0,0,0] [3,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N416

namespace EFLM36Bulk.D003N417
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T051.g420,[9,1,8,5,7,6,0,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T052.g428,[9,1,8,5,7,6,3,4,2,0,10,11,12]⟩,⟨EFLM36Tree.T052.g425,[9,7,5,3,8,0,2,1,6,4,10,11,12]⟩,⟨EFLM36Tree.T056.g455,[9,7,0,2,8,3,4,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T056.g459,[9,2,8,7,0,6,4,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T055.g450,[9,1,8,7,6,5,3,4,2,0,10,11,12]⟩,⟨EFLM36Tree.T055.g447,[9,1,8,7,6,5,2,3,4,0,10,11,12]⟩,⟨EFLM36Tree.T053.g435,[9,2,8,7,1,5,3,4,0,6,10,11,12]⟩,⟨EFLM36Tree.T053.g435,[9,2,8,7,1,5,4,3,0,6,10,11,12]⟩,⟨EFLM36Tree.T051.g422,[9,2,8,7,1,5,0,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g457,[9,1,8,7,0,5,2,3,4,6,10,11,12]⟩,⟨EFLM36Tree.T056.g460,[9,1,8,7,0,5,4,3,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[true,false,false,false,true,false,false,false,false]] 9 [73,36,34,34,33,32,0,0,0] [2,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N417

namespace EFLM36Bulk.D003N418
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g435,[9,7,1,2,8,0,5,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g422,[9,7,1,2,8,3,5,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T056.g460,[9,7,0,1,8,2,5,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g458,[9,0,7,5,8,4,1,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false]] 9 [73,36,35,34,32,32,0,0,0] [2,1,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N418

namespace EFLM36Bulk.D003N419
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g434,[9,7,1,0,8,4,5,6,2,3,10,11,12]⟩,⟨EFLM36Tree.T057.g470,[9,7,0,1,8,4,3,6,2,5,10,11,12]⟩,⟨EFLM36Tree.T052.g423,[9,7,5,0,8,4,2,1,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] 9 [73,37,34,34,32,32,0,0,0] [2,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N419

namespace EFLM36Bulk.D003N422
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T052.g425,[9,7,3,5,8,0,6,2,1,4,10,11,12]⟩,⟨EFLM36Tree.T056.g459,[9,2,7,8,0,6,1,4,3,5,10,11,12]⟩,⟨EFLM36Tree.T056.g455,[9,7,2,0,8,3,6,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T055.g447,[9,1,7,8,6,5,4,2,3,0,10,11,12]⟩,⟨EFLM36Tree.T051.g420,[9,1,5,8,7,6,2,0,4,3,10,11,12]⟩,⟨EFLM36Tree.T052.g428,[9,1,5,8,7,6,2,3,4,0,10,11,12]⟩,⟨EFLM36Tree.T055.g450,[9,1,7,8,6,5,2,3,4,0,10,11,12]⟩,⟨EFLM36Tree.T051.g422,[9,2,7,8,1,5,3,0,4,6,10,11,12]⟩,⟨EFLM36Tree.T053.g435,[9,2,7,8,1,5,0,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g460,[9,1,7,8,0,5,2,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g457,[9,1,7,8,0,5,4,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false]] 9 [74,36,34,33,33,32,0,0,0] [2,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N422

namespace EFLM36Bulk.D003N423
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g435,[9,7,2,1,8,0,5,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g422,[9,7,2,1,8,3,5,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T056.g460,[9,7,1,0,8,2,5,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g458,[9,0,5,7,8,4,1,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false]] 9 [74,36,35,33,32,32,0,0,0] [2,1,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N423

namespace EFLM36Bulk.D003N424
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T052.g428,[9,5,1,7,8,2,6,0,3,4,10,11,12]⟩,⟨EFLM36Tree.T051.g420,[9,5,1,7,8,2,6,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T055.g450,[9,7,1,6,8,2,5,3,4,0,10,11,12]⟩,⟨EFLM36Tree.T052.g429,[9,7,0,5,8,2,4,1,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false]] 9 [74,37,34,33,32,32,0,0,0] [2,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N424

namespace EFLM36Bulk.D003N425
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T056.g457,[9,7,1,0,8,4,5,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false]] 9 [74,37,35,32,32,32,0,0,0] [2,0,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N425

namespace EFLM36Bulk.D003N426
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T055.g451,[9,1,7,8,2,5,4,3,6,0,10,11,12]⟩,⟨EFLM36Tree.T055.g451,[9,1,8,7,2,5,3,4,6,0,10,11,12]⟩,⟨EFLM36Tree.T053.g432,[9,2,7,8,3,5,0,4,6,1,10,11,12]⟩,⟨EFLM36Tree.T053.g432,[9,7,2,3,8,0,5,6,4,1,10,11,12]⟩,⟨EFLM36Tree.T055.g451,[9,8,1,2,7,3,5,6,4,0,10,11,12]⟩,⟨EFLM36Tree.T055.g451,[9,8,2,1,7,3,6,5,4,0,10,11,12]⟩,⟨EFLM36Tree.T053.g431,[9,8,2,0,7,3,5,4,6,1,10,11,12]⟩,⟨EFLM36Tree.T053.g431,[9,8,0,2,7,3,4,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T055.g452,[9,2,7,8,3,6,1,4,5,0,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false]] 9 [75,36,34,33,32,32,0,0,0] [1,1,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N426

namespace EFLM36Bulk.D003N427
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T055.g452,[9,7,2,3,8,1,6,4,5,0,10,11,12]⟩,⟨EFLM36Tree.T054.g443,[9,7,1,2,8,3,6,0,4,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false]] 9 [75,36,35,32,32,32,0,0,0] [1,1,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N427
