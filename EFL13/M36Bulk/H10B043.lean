module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T009
public import EFL13.M36Tree.T010
public import EFL13.M36Tree.T011
public import EFL13.M36Tree.T012
public import EFL13.M36Tree.T013
public import EFL13.M36Tree.T014
public import EFL13.M36Tree.T015
public import EFL13.M36Tree.T016
public import EFL13.M36Tree.T017
@[expose] public section

namespace EFLM36Bulk.D004N024
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g102,[4,8,6,2,5,7,0,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g112,[6,8,4,0,5,7,2,3,1,9,10,11,12]⟩]
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false]] 10 [35,34,32,20,20,17,0,0,0,0] [2,3,4,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N024

namespace EFLM36Bulk.D004N025
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g104,[4,8,6,2,5,7,0,1,3,9,10,11,12]⟩]
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [35,34,32,21,20,16,0,0,0,0] [2,3,4,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N025

namespace EFLM36Bulk.D004N026
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T011.g100,[6,1,8,5,7,0,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[5,1,8,6,7,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[5,1,8,6,7,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[5,8,1,6,0,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[6,8,1,5,0,7,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[5,8,1,6,0,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T011.g99,[5,8,0,4,6,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g138,[7,2,5,8,6,0,1,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[6,8,1,4,0,7,3,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[6,1,8,4,7,0,3,2,5,9,10,11,12]⟩]
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [35,34,33,20,20,16,0,0,0,0] [2,3,3,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N026

namespace EFLM36Bulk.D004N027
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g103,[4,6,8,2,3,7,0,1,5,9,10,11,12]⟩,⟨EFLM36Tree.T017.g147,[0,6,8,1,2,7,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g147,[0,6,8,2,1,7,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[7,0,4,6,8,5,2,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[7,0,4,8,6,5,2,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T017.g142,[0,6,8,1,4,7,3,5,2,9,10,11,12]⟩]
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [35,35,32,20,20,16,0,0,0,0] [2,2,4,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N027

namespace EFLM36Bulk.D004N033
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false]] 10 [36,34,34,21,19,17,0,0,0,0] [3,3,3,0,0,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N033

namespace EFLM36Bulk.D004N034
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g116,[7,1,0,2,8,6,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[7,2,0,1,8,6,4,5,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false]] 10 [36,35,34,20,19,17,0,0,0,0] [3,2,3,1,0,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N034

namespace EFLM36Bulk.D004N035
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T015.g132,[7,1,0,2,8,6,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T012.g109,[7,0,5,1,8,6,3,4,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false]] 10 [36,35,34,21,18,17,0,0,0,0] [3,2,3,0,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N035

namespace EFLM36Bulk.D004N036
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T015.g132,[7,2,0,1,8,6,3,5,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false]] 10 [36,35,34,21,19,16,0,0,0,0] [3,2,3,0,0,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N036

namespace EFLM36Bulk.D004N037
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g116,[7,1,2,0,8,6,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[7,1,2,0,8,6,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[7,2,1,0,8,6,3,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g83,[6,0,1,2,8,7,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T009.g83,[6,0,1,2,7,8,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T013.g110,[7,2,0,1,6,8,3,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g83,[6,1,0,2,8,7,3,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g83,[6,1,0,2,7,8,3,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g110,[7,0,2,1,6,8,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T014.g123,[6,1,2,0,8,7,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T014.g123,[6,1,2,0,7,8,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g133,[7,3,2,1,6,8,4,0,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false]] 10 [36,35,35,20,18,17,0,0,0,0] [3,2,2,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N037

namespace EFLM36Bulk.D004N038
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g109,[7,0,1,5,8,6,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T009.g83,[6,1,2,0,8,7,3,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g83,[6,1,2,0,7,8,3,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g110,[7,0,1,2,6,8,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T009.g83,[0,6,7,8,1,2,4,3,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false]] 10 [36,35,35,20,19,16,0,0,0,0] [3,2,2,1,0,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N038

namespace EFLM36Bulk.D004N039
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T016.g137,[7,2,1,0,8,6,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T014.g123,[6,1,0,2,8,7,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T014.g123,[6,1,0,2,7,8,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g133,[7,3,1,2,6,8,4,0,5,9,10,11,12]⟩,⟨EFLM36Tree.T009.g83,[0,6,8,7,1,2,4,3,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false]] 10 [36,35,35,21,18,16,0,0,0,0] [3,2,2,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N039

namespace EFLM36Bulk.D004N040
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g114,[2,7,6,8,4,0,5,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[2,7,6,8,0,4,5,3,1,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false]] 10 [37,34,34,20,19,17,0,0,0,0] [2,3,3,1,0,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N040
