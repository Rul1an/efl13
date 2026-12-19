module
public import EFL13.M36Bulk.H10B042
public import EFL13.M36Bulk.H10B043
public import EFL13.M36Bulk.H10B044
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

namespace EFLM36Bulk.D004N015
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,true,false,true,false,false,false,false]] 11 [19,16,16,16,11,10,9,0,0,0,0] [2,4,4,4,0,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N015

namespace EFLM36Bulk.D004N016
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false]] 11 [19,16,16,16,11,11,8,0,0,0,0] [2,4,4,4,0,0,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N016

namespace EFLM36Bulk.D004N017
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T016.g135,[6,1,8,7,5,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[6,2,8,7,0,4,3,1,5,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[6,2,8,7,4,0,3,1,5,9,10,11,12]⟩,⟨EFLM36Tree.T012.g102,[4,6,8,2,5,7,0,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g112,[6,4,8,0,5,7,2,3,1,9,10,11,12]⟩]
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false]] 11 [19,17,16,16,10,10,9,0,0,0,0] [2,3,4,4,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N017

namespace EFLM36Bulk.D004N018
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T015.g130,[6,1,8,7,0,5,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[6,1,8,7,5,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g126,[6,1,8,7,0,3,4,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T012.g104,[4,6,8,2,5,7,0,1,3,9,10,11,12]⟩]
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false]] 11 [19,17,16,16,11,10,8,0,0,0,0] [2,3,4,4,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N018

namespace EFLM36Bulk.D004N019
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,17,17,16,10,10,8,0,0,0,0] [2,3,3,4,1,1,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,false,true,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,false,true,false,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D004N020.done,EFLM36Bulk.D004N021.done,EFLM36Bulk.D004N022.done,EFLM36Bulk.D004N023.done,EFLM36Bulk.D004N024.done,EFLM36Bulk.D004N025.done,EFLM36Bulk.D004N026.done,EFLM36Bulk.D004N027.done,True.intro⟩
end EFLM36Bulk.D004N019

namespace EFLM36Bulk.D004N029
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T016.g140,[1,7,6,8,5,0,4,2,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false]] 11 [18,18,16,16,11,9,9,0,0,0,0] [3,3,4,4,0,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N029

namespace EFLM36Bulk.D004N030
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g116,[7,0,1,2,8,6,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[7,0,2,1,8,6,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[7,0,1,2,8,6,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[5,7,0,8,1,6,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g113,[0,7,4,8,2,6,5,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[1,7,6,8,5,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[0,7,5,8,1,6,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[0,7,6,8,1,5,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[5,7,8,0,1,6,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g113,[0,7,8,4,2,6,5,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[1,7,8,6,5,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[0,7,8,5,1,6,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[0,7,8,6,1,5,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g147,[2,7,6,8,1,0,5,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g103,[2,7,6,8,3,4,5,0,1,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[7,5,1,4,8,6,3,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[2,7,6,8,3,0,5,1,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false,false]] 11 [18,18,17,16,10,9,9,0,0,0,0] [3,3,3,4,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N030

namespace EFLM36Bulk.D004N031
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g109,[7,5,0,1,8,6,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[7,0,1,2,8,6,3,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[7,0,2,1,8,6,3,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[1,7,6,8,5,0,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T017.g144,[1,7,6,8,5,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[5,7,0,8,1,6,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[0,7,6,8,1,5,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[1,7,8,6,5,0,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T017.g144,[1,7,8,6,5,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[5,7,8,0,1,6,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[0,7,8,6,1,5,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T017.g147,[1,7,6,8,2,0,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[7,0,1,4,8,6,3,5,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false]] 11 [18,18,17,16,11,9,8,0,0,0,0] [3,3,3,4,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N031

namespace EFLM36Bulk.D004N032
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false]] 11 [18,18,17,17,10,9,8,0,0,0,0] [3,3,3,3,1,1,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,true,false,false,false,false],[false,true,false,false,true,true,false,false,false,false],[false,true,false,true,false,true,false,false,false,false],[false,true,false,true,true,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false],[false,true,true,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false],[true,false,false,true,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D004N033.done,EFLM36Bulk.D004N034.done,EFLM36Bulk.D004N035.done,EFLM36Bulk.D004N036.done,EFLM36Bulk.D004N037.done,EFLM36Bulk.D004N038.done,EFLM36Bulk.D004N039.done,EFLM36Bulk.D004N040.done,EFLM36Bulk.D004N041.done,EFLM36Bulk.D004N042.done,EFLM36Bulk.D004N043.done,EFLM36Bulk.D004N044.done,EFLM36Bulk.D004N045.done,EFLM36Bulk.D004N046.done,True.intro⟩
end EFLM36Bulk.D004N032

namespace EFLM36Bulk.D004N047
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T016.g137,[7,1,0,2,8,6,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[7,1,2,0,8,6,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T014.g123,[6,0,1,2,8,7,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T014.g123,[6,0,1,2,7,8,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g133,[7,1,3,2,6,8,4,0,5,9,10,11,12]⟩,⟨EFLM36Tree.T009.g83,[0,8,6,7,1,2,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g135,[1,7,6,8,5,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g148,[1,7,6,8,0,5,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g145,[5,8,0,7,6,1,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g143,[5,8,0,7,6,1,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g135,[7,1,5,0,8,6,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[1,7,6,8,2,0,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g136,[1,7,6,8,3,0,4,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g135,[1,7,8,6,5,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[1,7,8,6,2,0,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g136,[1,7,8,6,3,0,4,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g133,[1,7,6,8,3,2,4,0,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false]] 11 [18,18,17,17,11,8,8,0,0,0,0] [3,3,3,3,0,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N047

namespace EFLM36Bulk.D004N048
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g114,[2,6,8,7,4,0,5,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[2,6,8,7,0,4,5,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T016.g135,[1,6,8,7,5,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g112,[4,6,8,0,5,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g102,[6,4,8,2,5,7,3,0,1,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false]] 11 [19,18,16,16,10,9,9,0,0,0,0] [2,3,4,4,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N048

namespace EFLM36Bulk.D004N049
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T015.g130,[1,6,8,7,0,5,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[1,6,8,7,5,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g126,[1,6,8,7,0,3,4,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T012.g104,[6,4,8,2,5,7,0,1,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false]] 11 [19,18,16,16,11,9,8,0,0,0,0] [2,3,4,4,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N049
