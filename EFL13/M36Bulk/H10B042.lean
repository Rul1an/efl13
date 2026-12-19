module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.R
public import EFL13.M36Tree.T009
public import EFL13.M36Tree.T010
public import EFL13.M36Tree.T011
public import EFL13.M36Tree.T012
public import EFL13.M36Tree.T013
public import EFL13.M36Tree.T015
public import EFL13.M36Tree.T016
public import EFL13.M36Tree.T018
public import EFL13.M36Tree.T051
public import EFL13.M36Tree.T052
public import EFL13.M36Tree.T053
public import EFL13.M36Tree.T054
public import EFL13.M36Tree.T055
public import EFL13.M36Tree.T056
public import EFL13.M36Tree.T057
@[expose] public section

namespace EFLM36Bulk.D003N435
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T051.g419,[2,9,5,7,8,1,3,0,4,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[2,9,5,7,8,1,0,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[2,9,7,5,8,0,1,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g456,[4,9,7,0,8,1,5,2,3,6,10,11,12]⟩,⟨EFLM36Tree.T055.g449,[2,9,7,6,8,1,3,4,5,0,10,11,12]⟩,⟨EFLM36Tree.T055.g449,[2,9,6,7,8,3,1,4,5,0,10,11,12]⟩,⟨EFLM36Tree.T054.g441,[1,9,6,7,8,2,3,0,4,5,10,11,12]⟩,⟨EFLM36Tree.T054.g445,[2,9,6,7,8,3,4,1,0,5,10,11,12]⟩,⟨EFLM36Tree.T052.g430,[0,4,7,9,8,2,3,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T057.g468,[1,4,7,9,8,2,5,0,3,6,10,11,12]⟩,⟨EFLM36Tree.T053.g437,[0,4,7,9,8,3,1,5,6,2,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [39,38,17,16,16,16,16,0,0,0] [1,2,1,2,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N435

namespace EFLM36Bulk.D003N436
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T052.g430,[0,4,9,7,8,2,3,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T057.g468,[1,4,9,7,8,2,5,0,3,6,10,11,12]⟩,⟨EFLM36Tree.T053.g437,[0,4,9,7,8,3,1,5,6,2,10,11,12]⟩,⟨EFLM36Tree.R.g472,[0,3,5,8,9,1,4,6,7,2,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [39,39,16,16,16,16,16,0,0,0] [1,1,2,2,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N436

namespace EFLM36Bulk.D004N009
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false]] 10 [34,34,34,21,21,17,0,0,0,0] [3,3,3,0,0,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N009

namespace EFLM36Bulk.D004N010
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g105,[7,0,5,8,6,4,3,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T012.g105,[7,0,5,8,4,6,3,1,2,9,10,11,12]⟩]
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false]] 10 [35,34,34,21,20,17,0,0,0,0] [2,3,3,0,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N010

namespace EFLM36Bulk.D004N011
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g106,[7,0,5,8,4,6,2,3,1,9,10,11,12]⟩]
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false]] 10 [35,34,34,21,21,16,0,0,0,0] [2,3,3,0,0,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N011

namespace EFLM36Bulk.D004N012
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T016.g137,[0,8,7,1,2,6,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[0,8,7,2,1,6,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g116,[0,8,7,1,2,6,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[7,1,0,6,8,5,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[7,1,0,5,8,6,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[7,1,0,8,6,5,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[7,1,0,8,5,6,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[7,3,2,6,8,0,1,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[5,8,7,1,4,6,2,0,3,9,10,11,12]⟩]
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false]] 10 [35,35,34,20,20,17,0,0,0,0] [2,2,3,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N012

namespace EFLM36Bulk.D004N013
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g109,[5,8,7,0,1,6,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[0,8,7,1,2,6,3,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[0,8,7,2,1,6,3,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[7,1,0,6,8,5,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[7,1,0,8,6,5,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[0,8,7,1,4,6,3,5,2,9,10,11,12]⟩]
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false]] 10 [35,35,34,21,20,16,0,0,0,0] [2,2,3,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N013

namespace EFLM36Bulk.D004N014
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T018.g155,[1,7,8,2,3,0,5,4,6,9,10,11,12]⟩,⟨EFLM36Tree.T018.g155,[1,7,8,2,0,3,5,4,6,9,10,11,12]⟩,⟨EFLM36Tree.T018.g152,[1,7,8,2,0,3,5,6,4,9,10,11,12]⟩,⟨EFLM36Tree.T018.g152,[1,7,8,0,3,2,5,6,4,9,10,11,12]⟩,⟨EFLM36Tree.T018.g155,[1,7,8,3,0,2,4,5,6,9,10,11,12]⟩,⟨EFLM36Tree.T009.g84,[7,1,2,5,8,6,0,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g87,[7,1,2,6,8,5,3,4,0,9,10,11,12]⟩,⟨EFLM36Tree.T018.g155,[1,7,8,0,3,2,4,5,6,9,10,11,12]⟩,⟨EFLM36Tree.T010.g87,[7,1,2,5,8,6,3,4,0,9,10,11,12]⟩,⟨EFLM36Tree.T009.g84,[7,1,2,8,5,6,0,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g87,[7,1,2,8,6,5,3,4,0,9,10,11,12]⟩,⟨EFLM36Tree.T010.g87,[7,1,2,8,5,6,3,4,0,9,10,11,12]⟩,⟨EFLM36Tree.T012.g107,[7,0,1,4,6,8,2,3,5,9,10,11,12]⟩]
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [35,35,35,20,20,16,0,0,0,0] [2,2,2,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N014

namespace EFLM36Bulk.D004N020
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,false,true,false,false,false,false]] 10 [34,34,32,21,20,17,0,0,0,0] [3,3,4,0,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N020

namespace EFLM36Bulk.D004N021
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [34,34,32,21,21,16,0,0,0,0] [3,3,4,0,0,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N021

namespace EFLM36Bulk.D004N022
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g114,[6,8,2,0,4,7,1,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[6,8,2,4,0,7,1,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g135,[6,8,1,5,0,7,2,3,4,9,10,11,12]⟩]
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,true,false,false,true,false,false,false,false]] 10 [34,34,33,20,20,17,0,0,0,0] [3,3,3,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N022

namespace EFLM36Bulk.D004N023
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T015.g126,[6,8,1,0,3,7,4,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[6,8,1,0,5,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[6,8,1,5,0,7,4,2,3,9,10,11,12]⟩]
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [34,34,33,21,20,16,0,0,0,0] [3,3,3,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N023
