module
public import EFL13.M36Bulk.H09B001
public import EFL13.M36Bulk.H09B002
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T112
public import EFL13.M36Tree.T113
public import EFL13.M36Tree.T114
public import EFL13.M36Tree.T115
public import EFL13.M36Tree.T121
public import EFL13.M36Tree.T122
public import EFL13.M36Tree.T123
public import EFL13.M36Tree.T126
public import EFL13.M36Tree.T127
public import EFL13.M36Tree.T138
public import EFL13.M36Tree.T139
@[expose] public section

namespace EFLM36Bulk.D001N019
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T113.g918,[9,11,10,5,3,4,1,6,2,7,0,8,12]⟩,⟨EFLM36Tree.T113.g918,[9,11,10,5,3,4,1,6,7,2,0,8,12]⟩,⟨EFLM36Tree.T113.g917,[9,11,10,5,3,4,1,6,0,7,2,8,12]⟩,⟨EFLM36Tree.T113.g920,[9,11,10,5,3,4,0,6,1,2,7,8,12]⟩,⟨EFLM36Tree.T113.g918,[10,11,9,6,3,4,0,5,7,2,1,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,true,false,false,false],[false,true,true,false,true,false,false,true,false,false]] 10 [22,21,21,20,19,18,18,17,16,0] [0,0,0,1,0,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N019

namespace EFLM36Bulk.D001N020
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T114.g926,[10,11,9,6,2,3,1,4,5,7,8,0,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,true,false,false,false],[false,true,true,false,true,true,false,false,false,false]] 10 [22,21,21,20,19,19,18,16,16,0] [0,0,0,1,0,0,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N020

namespace EFLM36Bulk.D001N021
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T113.g913,[9,11,10,6,3,4,5,1,2,7,0,8,12]⟩,⟨EFLM36Tree.T113.g913,[9,11,10,6,3,4,5,1,7,2,0,8,12]⟩,⟨EFLM36Tree.T112.g911,[9,11,10,6,3,4,5,2,0,7,1,8,12]⟩,⟨EFLM36Tree.T113.g913,[9,11,10,6,3,4,5,7,1,2,0,8,12]⟩,⟨EFLM36Tree.T112.g911,[9,11,10,6,3,4,5,0,7,2,1,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,true,false,false,false],[false,true,true,true,false,false,false,true,false,false]] 10 [22,21,21,21,18,18,18,17,16,0] [0,0,0,0,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N021

namespace EFLM36Bulk.D001N022
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T114.g925,[9,11,10,5,2,3,4,6,7,1,0,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,true,false,false,false],[false,true,true,true,true,false,false,false,false,false]] 10 [22,21,21,21,19,18,18,16,16,0] [0,0,0,0,0,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N022

namespace EFLM36Bulk.D001N027
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T139.g1123,[10,9,11,2,3,5,6,4,0,1,7,8,12]⟩,⟨EFLM36Tree.T138.g1118,[10,11,9,5,6,2,7,4,3,8,0,1,12]⟩,⟨EFLM36Tree.T139.g1123,[10,9,11,2,5,3,6,4,0,1,7,8,12]⟩,⟨EFLM36Tree.T139.g1123,[10,9,11,2,5,6,3,4,0,1,7,8,12]⟩,⟨EFLM36Tree.T139.g1122,[10,9,11,3,5,2,7,4,0,1,8,6,12]⟩,⟨EFLM36Tree.T138.g1118,[10,11,9,5,2,7,6,4,3,8,0,1,12]⟩,⟨EFLM36Tree.T139.g1122,[10,9,11,3,2,7,5,4,0,1,8,6,12]⟩,⟨EFLM36Tree.T139.g1123,[10,9,11,5,2,3,6,4,0,1,7,8,12]⟩,⟨EFLM36Tree.T139.g1123,[10,9,11,5,2,6,3,4,0,1,7,8,12]⟩,⟨EFLM36Tree.T139.g1122,[10,9,11,5,3,2,7,4,0,1,8,6,12]⟩,⟨EFLM36Tree.T139.g1123,[10,9,11,5,6,2,3,4,0,1,7,8,12]⟩,⟨EFLM36Tree.T138.g1118,[10,9,11,5,6,2,7,4,0,1,3,8,12]⟩,⟨EFLM36Tree.T139.g1122,[10,9,11,5,2,7,3,4,0,1,8,6,12]⟩,⟨EFLM36Tree.T138.g1118,[10,9,11,5,2,7,6,4,0,1,3,8,12]⟩,⟨EFLM36Tree.T138.g1118,[10,11,9,2,7,5,6,4,3,8,0,1,12]⟩,⟨EFLM36Tree.T139.g1122,[10,9,11,2,7,3,5,4,0,1,8,6,12]⟩,⟨EFLM36Tree.T139.g1122,[10,9,11,2,7,5,3,4,0,1,8,6,12]⟩,⟨EFLM36Tree.T138.g1118,[10,9,11,2,7,5,6,4,0,1,3,8,12]⟩,⟨EFLM36Tree.T139.g1121,[10,9,11,2,7,3,8,4,0,1,5,6,12]⟩,⟨EFLM36Tree.T138.g1115,[10,9,11,1,6,2,7,4,0,5,3,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,true,false,false,true,true,false]] 10 [20,20,20,20,19,18,18,17,17,0] [1,1,1,1,0,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N027

namespace EFLM36Bulk.D001N028
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,true,true,false,true,false,false]] 10 [20,20,20,20,19,19,18,17,16,0] [1,1,1,1,0,0,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,true,false],[false,false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N029.done,EFLM36Bulk.D001N030.done,EFLM36Bulk.D001N031.done,EFLM36Bulk.D001N032.done,True.intro⟩
end EFLM36Bulk.D001N028

namespace EFLM36Bulk.D001N033
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T115.g934,[10,9,11,0,2,3,1,4,5,6,7,8,12]⟩,⟨EFLM36Tree.T115.g934,[10,9,11,0,2,1,3,4,5,6,7,8,12]⟩,⟨EFLM36Tree.T126.g1024,[10,9,11,6,2,1,7,3,4,5,0,8,12]⟩,⟨EFLM36Tree.T115.g934,[10,9,11,0,1,2,3,4,5,6,7,8,12]⟩,⟨EFLM36Tree.T126.g1024,[10,9,11,6,1,7,2,3,4,5,0,8,12]⟩,⟨EFLM36Tree.T126.g1024,[10,9,11,1,7,6,2,3,4,5,0,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,true,true,true,false,false,false]] 10 [20,20,20,20,19,19,19,16,16,0] [1,1,1,1,0,0,0,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N033

namespace EFLM36Bulk.D001N034
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T138.g1120,[10,11,9,4,5,6,2,7,3,8,0,1,12]⟩,⟨EFLM36Tree.T138.g1120,[10,11,9,4,5,2,6,7,3,8,0,1,12]⟩,⟨EFLM36Tree.T139.g1125,[10,11,9,4,5,2,3,7,8,6,0,1,12]⟩,⟨EFLM36Tree.T138.g1119,[10,11,9,4,5,2,7,6,3,8,0,1,12]⟩,⟨EFLM36Tree.T138.g1119,[10,11,9,4,5,2,7,3,8,6,0,1,12]⟩,⟨EFLM36Tree.T138.g1120,[10,11,9,4,2,5,6,7,3,8,0,1,12]⟩,⟨EFLM36Tree.T139.g1125,[10,11,9,4,2,5,3,7,8,6,0,1,12]⟩,⟨EFLM36Tree.T139.g1125,[10,11,9,4,2,3,5,7,8,6,0,1,12]⟩,⟨EFLM36Tree.T138.g1117,[10,11,9,4,1,2,3,6,7,8,0,5,12]⟩,⟨EFLM36Tree.T139.g1124,[10,11,9,4,3,2,7,8,5,6,0,1,12]⟩,⟨EFLM36Tree.T138.g1116,[10,11,9,4,2,1,6,7,3,8,0,5,12]⟩,⟨EFLM36Tree.T138.g1119,[10,11,9,4,2,7,5,6,3,8,0,1,12]⟩,⟨EFLM36Tree.T138.g1119,[10,11,9,4,2,7,5,3,8,6,0,1,12]⟩,⟨EFLM36Tree.T139.g1124,[10,11,9,4,2,7,3,8,5,6,0,1,12]⟩,⟨EFLM36Tree.T138.g1116,[10,11,9,4,1,6,2,7,3,8,0,5,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false],[true,false,false,false,false,false,false,true,true,false]] 10 [21,20,20,20,18,18,18,17,17,0] [0,1,1,1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N034

namespace EFLM36Bulk.D001N035
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false],[true,false,false,false,true,false,false,true,false,false]] 10 [21,20,20,20,19,18,18,17,16,0] [0,1,1,1,0,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N036.done,True.intro⟩
end EFLM36Bulk.D001N035

namespace EFLM36Bulk.D001N041
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T115.g933,[10,11,9,4,2,0,1,5,6,3,8,7,12]⟩,⟨EFLM36Tree.T115.g933,[10,11,9,4,0,2,1,5,6,3,7,8,12]⟩,⟨EFLM36Tree.T127.g1026,[10,11,9,3,6,2,1,4,5,7,0,8,12]⟩,⟨EFLM36Tree.T115.g933,[10,11,9,4,0,1,2,5,6,3,7,8,12]⟩,⟨EFLM36Tree.T127.g1026,[10,11,9,3,6,1,2,4,5,7,0,8,12]⟩,⟨EFLM36Tree.T127.g1025,[10,11,9,3,2,1,7,4,5,6,8,0,12]⟩,⟨EFLM36Tree.T127.g1026,[10,11,9,3,1,6,2,4,5,7,0,8,12]⟩,⟨EFLM36Tree.T127.g1025,[10,11,9,3,1,7,2,4,5,6,8,0,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false],[true,false,false,false,true,true,false,false,false,false]] 10 [21,20,20,20,19,19,18,16,16,0] [0,1,1,1,0,0,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N041

namespace EFLM36Bulk.D001N042
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T122.g992,[10,11,9,4,5,2,3,6,1,7,0,8,12]⟩,⟨EFLM36Tree.T122.g992,[10,11,9,4,5,2,3,1,7,6,0,8,12]⟩,⟨EFLM36Tree.T122.g990,[10,11,9,4,5,2,6,3,1,7,0,8,12]⟩,⟨EFLM36Tree.T122.g990,[10,11,9,4,5,2,6,1,7,3,0,8,12]⟩,⟨EFLM36Tree.T123.g998,[10,11,9,4,5,2,1,7,3,6,0,8,12]⟩,⟨EFLM36Tree.T123.g998,[10,11,9,4,5,2,1,7,6,3,0,8,12]⟩,⟨EFLM36Tree.T121.g980,[10,11,9,4,5,3,0,6,1,7,2,8,12]⟩,⟨EFLM36Tree.T122.g990,[10,11,9,4,5,6,2,3,1,7,0,8,12]⟩,⟨EFLM36Tree.T122.g990,[10,11,9,4,5,6,2,1,7,3,0,8,12]⟩,⟨EFLM36Tree.T123.g995,[10,11,9,4,5,6,1,7,2,3,0,8,12]⟩,⟨EFLM36Tree.T123.g998,[10,11,9,4,5,1,2,7,3,6,0,8,12]⟩,⟨EFLM36Tree.T123.g998,[10,11,9,4,5,1,2,7,6,3,0,8,12]⟩,⟨EFLM36Tree.T121.g980,[10,11,9,4,5,0,3,6,1,7,2,8,12]⟩,⟨EFLM36Tree.T123.g995,[10,11,9,4,5,1,6,7,2,3,0,8,12]⟩,⟨EFLM36Tree.T121.g983,[10,11,9,4,5,0,1,6,7,3,2,8,12]⟩,⟨EFLM36Tree.T123.g994,[10,11,9,4,5,1,7,2,3,6,0,8,12]⟩,⟨EFLM36Tree.T123.g994,[10,11,9,4,5,1,7,2,6,3,0,8,12]⟩,⟨EFLM36Tree.T121.g978,[10,11,9,4,5,0,6,3,1,7,2,8,12]⟩,⟨EFLM36Tree.T123.g994,[10,11,9,4,5,1,7,6,2,3,0,8,12]⟩,⟨EFLM36Tree.T121.g978,[10,11,9,4,5,0,6,1,7,3,2,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false],[true,true,false,false,false,false,false,true,false,false]] 10 [21,21,20,20,18,18,18,17,16,0] [0,0,1,1,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N042

namespace EFLM36Bulk.D001N043
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T115.g931,[10,11,9,4,5,0,2,6,3,1,7,8,12]⟩,⟨EFLM36Tree.T115.g931,[10,11,9,4,5,0,2,6,1,3,7,8,12]⟩,⟨EFLM36Tree.T126.g1020,[10,11,9,3,4,6,2,5,1,7,0,8,12]⟩,⟨EFLM36Tree.T115.g932,[10,11,9,4,5,0,1,6,2,3,7,8,12]⟩,⟨EFLM36Tree.T127.g1027,[10,11,9,3,4,2,1,5,7,6,8,0,12]⟩,⟨EFLM36Tree.T127.g1027,[10,11,9,3,4,1,2,5,7,6,8,0,12]⟩,⟨EFLM36Tree.T126.g1022,[10,11,9,3,4,1,7,5,6,2,0,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false],[true,true,false,false,true,false,false,false,false,false]] 10 [21,21,20,20,19,18,18,16,16,0] [0,0,1,1,0,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N043
