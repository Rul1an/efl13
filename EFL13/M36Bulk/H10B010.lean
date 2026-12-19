module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T070
public import EFL13.M36Tree.T072
public import EFL13.M36Tree.T074
public import EFL13.M36Tree.T075
public import EFL13.M36Tree.T084
public import EFL13.M36Tree.T085
public import EFL13.M36Tree.T086
@[expose] public section

namespace EFLM36Bulk.D002N018
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T085.g690,[9,7,8,10,4,1,0,5,2,3,6,11,12]⟩,⟨EFLM36Tree.T085.g690,[9,7,8,10,4,0,5,1,2,3,6,11,12]⟩,⟨EFLM36Tree.T075.g615,[9,8,10,6,0,1,2,3,4,5,7,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[true,false,false,false,false,true,true,false,false,false]] 10 [35,20,20,20,20,19,19,16,0,0] [2,1,1,1,1,0,0,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N018

namespace EFLM36Bulk.D002N019
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T084.g688,[9,10,7,8,3,1,0,5,4,6,2,11,12]⟩,⟨EFLM36Tree.T084.g688,[9,10,7,8,3,0,5,1,4,6,2,11,12]⟩,⟨EFLM36Tree.T085.g690,[9,7,10,8,4,1,0,5,2,3,6,11,12]⟩,⟨EFLM36Tree.T085.g690,[9,7,10,8,4,0,5,1,2,3,6,11,12]⟩,⟨EFLM36Tree.T085.g689,[9,10,7,8,3,4,0,1,5,6,2,11,12]⟩,⟨EFLM36Tree.T084.g686,[9,10,7,8,3,4,0,5,1,6,2,11,12]⟩,⟨EFLM36Tree.T086.g704,[9,8,10,7,4,3,1,5,2,0,6,11,12]⟩,⟨EFLM36Tree.T086.g704,[9,8,10,7,4,3,5,1,2,0,6,11,12]⟩,⟨EFLM36Tree.T086.g703,[9,8,10,7,4,3,1,6,2,0,5,11,12]⟩,⟨EFLM36Tree.T085.g694,[9,10,8,7,4,2,3,5,1,6,0,11,12]⟩,⟨EFLM36Tree.T086.g697,[9,10,8,7,4,2,3,1,6,5,0,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[true,true,false,false,false,false,false,true,false,false]] 10 [35,21,20,20,20,18,18,17,0,0] [2,0,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N019

namespace EFLM36Bulk.D002N020
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T084.g688,[9,8,7,10,3,1,0,5,2,4,6,11,12]⟩,⟨EFLM36Tree.T084.g688,[9,8,7,10,3,0,5,1,2,4,6,11,12]⟩,⟨EFLM36Tree.T086.g704,[9,8,7,10,3,4,1,5,2,0,6,11,12]⟩,⟨EFLM36Tree.T086.g704,[9,8,7,10,3,4,5,1,2,0,6,11,12]⟩,⟨EFLM36Tree.T086.g703,[9,8,7,10,3,4,1,6,2,0,5,11,12]⟩,⟨EFLM36Tree.T075.g612,[9,10,6,8,0,4,2,3,1,5,7,11,12]⟩,⟨EFLM36Tree.T075.g614,[9,10,8,6,4,0,1,2,5,3,7,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[true,true,false,false,false,true,false,false,false,false]] 10 [35,21,20,20,20,19,18,16,0,0] [2,0,1,1,1,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N020

namespace EFLM36Bulk.D002N021
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T085.g696,[9,8,7,10,2,3,1,5,4,0,6,11,12]⟩,⟨EFLM36Tree.T085.g696,[9,8,7,10,2,3,5,1,4,0,6,11,12]⟩,⟨EFLM36Tree.T085.g695,[9,8,7,10,2,3,1,6,4,0,5,11,12]⟩,⟨EFLM36Tree.T075.g615,[9,8,6,10,0,1,2,3,4,5,7,11,12]⟩,⟨EFLM36Tree.T085.g694,[9,10,7,8,2,3,4,5,1,6,0,11,12]⟩,⟨EFLM36Tree.T086.g697,[9,10,7,8,2,3,4,1,6,5,0,11,12]⟩,⟨EFLM36Tree.T075.g614,[9,10,6,8,0,1,4,2,5,3,7,11,12]⟩,⟨EFLM36Tree.T075.g613,[9,10,6,8,0,1,4,5,2,3,7,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [35,21,21,20,20,18,18,16,0,0] [2,0,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N021

namespace EFLM36Bulk.D002N023
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T070.g571,[9,10,8,7,5,3,0,6,4,1,2,11,12]⟩,⟨EFLM36Tree.T072.g589,[9,10,8,7,5,2,3,6,4,1,0,11,12]⟩,⟨EFLM36Tree.T070.g575,[9,10,8,7,5,1,2,3,4,0,6,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,true,true,false,false]] 10 [34,22,20,20,20,19,17,17,0,0] [3,0,1,1,1,0,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N023

namespace EFLM36Bulk.D002N024
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T070.g571,[9,10,7,8,5,3,0,6,4,1,2,11,12]⟩,⟨EFLM36Tree.T070.g572,[9,10,7,8,5,3,4,0,6,1,2,11,12]⟩,⟨EFLM36Tree.T072.g588,[9,10,8,7,5,4,2,6,3,1,0,11,12]⟩,⟨EFLM36Tree.T072.g590,[9,10,8,7,5,4,2,3,6,1,0,11,12]⟩,⟨EFLM36Tree.T070.g574,[9,10,8,7,5,4,1,2,3,0,6,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,true,false,false,false,false],[false,false,true,false,false,false,true,true,false,false]] 10 [34,22,21,20,20,18,17,17,0,0] [3,0,0,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N024

namespace EFLM36Bulk.D002N025
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T072.g588,[9,10,7,8,5,2,4,6,3,1,0,11,12]⟩,⟨EFLM36Tree.T074.g606,[9,10,8,7,5,3,1,2,4,6,0,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,true,false,false,false,false],[false,false,true,false,false,true,true,false,false,false]] 10 [34,22,21,20,20,19,17,16,0,0] [3,0,0,1,1,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N025

namespace EFLM36Bulk.D002N026
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T072.g589,[9,10,7,8,5,2,3,6,4,1,0,11,12]⟩,⟨EFLM36Tree.T072.g590,[9,10,7,8,5,2,3,4,6,1,0,11,12]⟩,⟨EFLM36Tree.T074.g606,[9,10,7,8,5,1,2,3,4,0,6,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,true,false,false,false,false],[false,false,true,true,false,false,true,false,false,false]] 10 [34,22,21,21,20,18,17,16,0,0] [3,0,0,0,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N026

namespace EFLM36Bulk.D002N027
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T070.g574,[9,10,7,8,5,1,2,4,3,0,6,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,true,false,false,false,false],[false,false,true,true,false,true,false,false,false,false]] 10 [34,22,21,21,20,19,16,16,0,0] [3,0,0,0,1,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N027

namespace EFLM36Bulk.D002N028
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T070.g575,[9,10,7,8,5,1,2,3,4,0,6,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false]] 10 [34,22,21,21,21,18,16,16,0,0] [3,0,0,0,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N028

namespace EFLM36Bulk.D002N029
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T085.g690,[9,10,7,8,4,1,0,5,6,2,3,11,12]⟩,⟨EFLM36Tree.T085.g690,[9,10,7,8,4,0,5,1,6,2,3,11,12]⟩,⟨EFLM36Tree.T084.g688,[9,7,10,8,3,1,0,5,2,4,6,11,12]⟩,⟨EFLM36Tree.T084.g688,[9,7,10,8,3,0,5,1,2,4,6,11,12]⟩,⟨EFLM36Tree.T086.g704,[9,10,8,7,4,3,5,1,6,2,0,11,12]⟩,⟨EFLM36Tree.T086.g704,[9,10,8,7,4,3,1,5,6,2,0,11,12]⟩,⟨EFLM36Tree.T086.g703,[9,10,8,7,4,3,1,6,5,2,0,11,12]⟩,⟨EFLM36Tree.T085.g689,[9,7,10,8,3,4,0,1,2,5,6,11,12]⟩,⟨EFLM36Tree.T084.g686,[9,7,10,8,3,4,0,5,2,1,6,11,12]⟩,⟨EFLM36Tree.T086.g697,[9,8,10,7,4,2,3,1,0,6,5,11,12]⟩,⟨EFLM36Tree.T085.g694,[9,8,10,7,4,2,3,5,0,1,6,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,true,false,false,false,false],[true,false,false,false,false,false,true,true,false,false]] 10 [35,22,20,20,20,18,17,17,0,0] [2,0,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N029

namespace EFLM36Bulk.D002N030
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T084.g688,[9,7,8,10,3,1,0,5,2,4,6,11,12]⟩,⟨EFLM36Tree.T084.g688,[9,7,8,10,3,0,5,1,2,4,6,11,12]⟩,⟨EFLM36Tree.T086.g704,[9,7,8,10,3,4,1,5,2,0,6,11,12]⟩,⟨EFLM36Tree.T086.g704,[9,7,8,10,3,4,5,1,2,0,6,11,12]⟩,⟨EFLM36Tree.T086.g703,[9,7,8,10,3,4,1,6,2,0,5,11,12]⟩,⟨EFLM36Tree.T075.g612,[9,6,10,8,0,4,2,3,1,5,7,11,12]⟩,⟨EFLM36Tree.T075.g614,[9,8,10,6,4,0,1,2,5,3,7,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,true,false,false,false,false],[true,false,false,false,false,true,true,false,false,false]] 10 [35,22,20,20,20,19,17,16,0,0] [2,0,1,1,1,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N030
