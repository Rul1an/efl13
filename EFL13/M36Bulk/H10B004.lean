module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T115
public import EFL13.M36Tree.T116
public import EFL13.M36Tree.T117
public import EFL13.M36Tree.T121
public import EFL13.M36Tree.T122
public import EFL13.M36Tree.T123
public import EFL13.M36Tree.T124
public import EFL13.M36Tree.T125
public import EFL13.M36Tree.T126
public import EFL13.M36Tree.T127
public import EFL13.M36Tree.T128
public import EFL13.M36Tree.T138
public import EFL13.M36Tree.T139
@[expose] public section

namespace EFLM36Bulk.D001N058
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T115.g935,[10,9,11,4,5,6,2,0,1,3,8,7,12]⟩,⟨EFLM36Tree.T115.g935,[10,9,11,4,5,6,2,0,3,1,8,7,12]⟩,⟨EFLM36Tree.T127.g1031,[10,9,11,3,4,5,6,2,1,7,0,8,12]⟩,⟨EFLM36Tree.T116.g937,[10,9,11,4,5,6,1,0,2,3,7,8,12]⟩,⟨EFLM36Tree.T128.g1038,[10,9,11,3,4,5,2,1,7,6,8,0,12]⟩,⟨EFLM36Tree.T128.g1034,[10,9,11,3,4,5,1,2,7,6,8,0,12]⟩,⟨EFLM36Tree.T128.g1036,[10,9,11,3,4,5,7,1,6,2,0,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,true,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false]] 10 [22,22,21,20,18,17,17,16,16,0] [0,0,0,1,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N058

namespace EFLM36Bulk.D001N059
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T116.g942,[10,9,11,3,4,6,1,5,2,7,8,0,12]⟩,⟨EFLM36Tree.T125.g1011,[10,9,11,2,3,5,1,4,7,0,6,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,true,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false]] 10 [22,22,21,20,19,17,16,16,16,0] [0,0,0,1,0,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N059

namespace EFLM36Bulk.D001N060
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T117.g945,[10,9,11,3,4,5,6,1,2,7,8,0,12]⟩,⟨EFLM36Tree.T125.g1013,[10,9,11,2,3,4,5,1,7,0,6,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,true,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false]] 10 [22,22,21,21,18,17,16,16,16,0] [0,0,0,0,1,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N060

namespace EFLM36Bulk.D001N061
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T117.g947,[10,9,11,2,3,5,6,4,0,7,8,1,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false]] 10 [22,22,21,21,19,16,16,16,16,0] [0,0,0,0,0,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N061

namespace EFLM36Bulk.D001N065
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T138.g1117,[11,9,10,6,7,8,4,0,5,1,2,3,12]⟩,⟨EFLM36Tree.T139.g1125,[11,9,10,7,8,6,4,1,0,2,3,5,12]⟩,⟨EFLM36Tree.T139.g1125,[11,9,10,7,6,8,4,1,0,2,3,5,12]⟩,⟨EFLM36Tree.T139.g1124,[11,9,10,8,5,6,4,0,1,3,2,7,12]⟩,⟨EFLM36Tree.T138.g1120,[11,9,10,7,3,8,4,0,1,2,5,6,12]⟩,⟨EFLM36Tree.T138.g1116,[11,9,10,7,3,8,4,0,5,2,1,6,12]⟩,⟨EFLM36Tree.T139.g1125,[11,9,10,6,7,8,4,1,0,2,3,5,12]⟩,⟨EFLM36Tree.T139.g1124,[11,9,10,5,8,6,4,0,1,3,2,7,12]⟩,⟨EFLM36Tree.T139.g1124,[11,9,10,5,6,8,4,0,1,3,2,7,12]⟩,⟨EFLM36Tree.T138.g1119,[11,9,10,6,3,8,4,1,0,5,2,7,12]⟩,⟨EFLM36Tree.T138.g1120,[11,9,10,3,8,7,4,0,1,2,5,6,12]⟩,⟨EFLM36Tree.T138.g1116,[11,9,10,3,8,7,4,0,5,2,1,6,12]⟩,⟨EFLM36Tree.T138.g1119,[11,9,10,3,8,6,4,1,0,5,2,7,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[false,false,false,true,false,false,true,true,true,false]] 10 [20,20,20,19,18,18,17,17,17,0] [1,1,1,0,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N065

namespace EFLM36Bulk.D001N066
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T123.g995,[11,9,10,2,3,7,4,5,0,1,6,8,12]⟩,⟨EFLM36Tree.T123.g994,[11,9,10,2,3,6,4,5,0,1,7,8,12]⟩,⟨EFLM36Tree.T123.g995,[11,9,10,2,7,3,4,5,0,1,6,8,12]⟩,⟨EFLM36Tree.T121.g983,[11,9,10,3,6,7,4,5,2,0,1,8,12]⟩,⟨EFLM36Tree.T123.g998,[11,9,10,3,7,6,4,5,0,1,2,8,12]⟩,⟨EFLM36Tree.T123.g994,[11,9,10,2,6,3,4,5,0,1,7,8,12]⟩,⟨EFLM36Tree.T123.g998,[11,9,10,3,6,7,4,5,0,1,2,8,12]⟩,⟨EFLM36Tree.T121.g978,[11,9,10,3,1,7,4,5,2,0,6,8,12]⟩,⟨EFLM36Tree.T122.g990,[11,9,10,3,1,7,4,5,0,6,2,8,12]⟩,⟨EFLM36Tree.T123.g995,[11,9,10,7,2,3,4,5,0,1,6,8,12]⟩,⟨EFLM36Tree.T121.g983,[11,9,10,6,3,7,4,5,2,0,1,8,12]⟩,⟨EFLM36Tree.T123.g998,[11,9,10,7,3,6,4,5,0,1,2,8,12]⟩,⟨EFLM36Tree.T121.g983,[11,9,10,6,7,3,4,5,2,0,1,8,12]⟩,⟨EFLM36Tree.T123.g998,[11,9,10,7,6,3,4,5,0,1,2,8,12]⟩,⟨EFLM36Tree.T121.g980,[11,9,10,6,1,7,4,5,2,0,3,8,12]⟩,⟨EFLM36Tree.T123.g994,[11,9,10,6,2,3,4,5,0,1,7,8,12]⟩,⟨EFLM36Tree.T123.g998,[11,9,10,6,3,7,4,5,0,1,2,8,12]⟩,⟨EFLM36Tree.T123.g998,[11,9,10,6,7,3,4,5,0,1,2,8,12]⟩,⟨EFLM36Tree.T122.g992,[11,9,10,6,1,7,4,5,0,2,3,8,12]⟩,⟨EFLM36Tree.T121.g978,[11,9,10,1,7,3,4,5,2,0,6,8,12]⟩,⟨EFLM36Tree.T122.g990,[11,9,10,1,7,3,4,5,0,6,2,8,12]⟩,⟨EFLM36Tree.T121.g980,[11,9,10,1,7,6,4,5,2,0,3,8,12]⟩,⟨EFLM36Tree.T122.g992,[11,9,10,1,7,6,4,5,0,2,3,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[false,false,false,true,true,false,true,true,false,false]] 10 [20,20,20,19,19,18,17,17,16,0] [1,1,1,0,0,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N066

namespace EFLM36Bulk.D001N067
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T115.g930,[11,9,10,1,2,3,4,5,6,0,7,8,12]⟩,⟨EFLM36Tree.T115.g930,[11,9,10,2,1,3,4,5,6,0,8,7,12]⟩,⟨EFLM36Tree.T126.g1023,[11,9,10,6,2,7,3,4,5,1,0,8,12]⟩,⟨EFLM36Tree.T115.g930,[11,9,10,2,3,1,4,5,6,0,8,7,12]⟩,⟨EFLM36Tree.T126.g1023,[11,9,10,6,7,2,3,4,5,1,0,8,12]⟩,⟨EFLM36Tree.T126.g1021,[11,9,10,6,1,7,3,4,5,2,0,8,12]⟩,⟨EFLM36Tree.T126.g1023,[11,9,10,7,6,2,3,4,5,1,0,8,12]⟩,⟨EFLM36Tree.T126.g1021,[11,9,10,1,7,6,3,4,5,2,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[false,false,false,true,true,true,true,false,false,false]] 10 [20,20,20,19,19,19,17,16,16,0] [1,1,1,0,0,0,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N067

namespace EFLM36Bulk.D001N068
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T138.g1120,[9,11,10,4,0,1,7,3,8,5,6,2,12]⟩,⟨EFLM36Tree.T138.g1120,[9,11,10,4,0,1,3,8,7,5,6,2,12]⟩,⟨EFLM36Tree.T139.g1125,[9,11,10,4,0,1,6,7,8,5,2,3,12]⟩,⟨EFLM36Tree.T138.g1119,[9,11,10,4,0,1,6,3,8,5,2,7,12]⟩,⟨EFLM36Tree.T139.g1125,[9,11,10,4,1,0,6,7,8,5,2,3,12]⟩,⟨EFLM36Tree.T138.g1119,[9,11,10,4,1,0,6,3,8,5,2,7,12]⟩,⟨EFLM36Tree.T139.g1124,[9,11,10,4,0,1,5,6,8,3,2,7,12]⟩,⟨EFLM36Tree.T138.g1117,[9,11,10,4,0,5,6,7,8,1,2,3,12]⟩,⟨EFLM36Tree.T138.g1116,[9,11,10,4,0,5,7,3,8,2,1,6,12]⟩,⟨EFLM36Tree.T138.g1116,[9,11,10,4,0,5,3,8,7,2,1,6,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,false,false,false,false,false,true,true,true,false]] 10 [21,20,20,18,18,18,17,17,17,0] [0,1,1,1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N068

namespace EFLM36Bulk.D001N069
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T122.g988,[9,11,10,4,2,3,5,6,7,0,1,8,12]⟩,⟨EFLM36Tree.T122.g987,[9,11,10,4,2,3,5,1,7,0,6,8,12]⟩,⟨EFLM36Tree.T124.g1004,[9,11,10,4,2,0,5,3,7,6,1,8,12]⟩,⟨EFLM36Tree.T124.g1004,[9,11,10,4,2,0,5,7,3,6,1,8,12]⟩,⟨EFLM36Tree.T124.g1002,[9,11,10,4,2,0,5,1,7,6,3,8,12]⟩,⟨EFLM36Tree.T124.g1003,[9,11,10,4,2,0,5,6,3,1,7,8,12]⟩,⟨EFLM36Tree.T124.g1005,[9,11,10,4,2,0,5,6,7,1,3,8,12]⟩,⟨EFLM36Tree.T124.g1004,[9,11,10,4,0,2,5,3,7,6,1,8,12]⟩,⟨EFLM36Tree.T124.g1004,[9,11,10,4,0,2,5,7,3,6,1,8,12]⟩,⟨EFLM36Tree.T124.g1002,[9,11,10,4,0,2,5,1,7,6,3,8,12]⟩,⟨EFLM36Tree.T122.g988,[11,9,10,5,6,7,4,2,3,0,1,8,12]⟩,⟨EFLM36Tree.T124.g1005,[11,9,10,5,7,6,4,0,2,1,3,8,12]⟩,⟨EFLM36Tree.T124.g1003,[9,11,10,4,0,2,5,6,3,1,7,8,12]⟩,⟨EFLM36Tree.T124.g1005,[9,11,10,4,0,2,5,6,7,1,3,8,12]⟩,⟨EFLM36Tree.T124.g1005,[11,9,10,5,6,7,4,0,2,1,3,8,12]⟩,⟨EFLM36Tree.T124.g1006,[9,11,10,4,0,1,5,6,7,2,3,8,12]⟩,⟨EFLM36Tree.T122.g987,[11,9,10,5,1,7,4,2,3,0,6,8,12]⟩,⟨EFLM36Tree.T124.g1002,[11,9,10,5,1,7,4,2,0,6,3,8,12]⟩,⟨EFLM36Tree.T124.g1002,[11,9,10,5,1,7,4,0,2,6,3,8,12]⟩,⟨EFLM36Tree.T122.g989,[9,11,10,4,0,6,5,1,7,2,3,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,false,false,true,false,false,true,true,false,false]] 10 [21,20,20,19,18,18,17,17,16,0] [0,1,1,0,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N069

namespace EFLM36Bulk.D001N070
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T115.g935,[11,9,10,6,3,1,4,5,0,2,8,7,12]⟩,⟨EFLM36Tree.T115.g935,[11,9,10,6,1,3,4,5,0,2,7,8,12]⟩,⟨EFLM36Tree.T128.g1036,[11,9,10,5,6,2,3,4,1,7,0,8,12]⟩,⟨EFLM36Tree.T116.g937,[11,9,10,6,2,3,4,5,0,1,8,7,12]⟩,⟨EFLM36Tree.T128.g1034,[11,9,10,5,6,7,3,4,2,1,0,8,12]⟩,⟨EFLM36Tree.T128.g1038,[11,9,10,5,6,7,3,4,1,2,0,8,12]⟩,⟨EFLM36Tree.T128.g1034,[11,9,10,5,7,6,3,4,2,1,0,8,12]⟩,⟨EFLM36Tree.T128.g1038,[11,9,10,5,7,6,3,4,1,2,0,8,12]⟩,⟨EFLM36Tree.T127.g1031,[11,9,10,5,1,7,3,4,2,6,8,0,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,false,false,true,true,false,true,false,false,false]] 10 [21,20,20,19,19,18,17,16,16,0] [0,1,1,0,0,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N070

namespace EFLM36Bulk.D001N071
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T116.g941,[11,9,10,6,1,2,3,4,5,7,8,0,12]⟩,⟨EFLM36Tree.T125.g1009,[11,9,10,5,1,7,2,3,4,0,6,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,false,false,true,true,true,false,false,false,false]] 10 [21,20,20,19,19,19,16,16,16,0] [0,1,1,0,0,0,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N071

namespace EFLM36Bulk.D001N072
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T121.g983,[9,11,10,4,5,2,3,6,7,0,1,8,12]⟩,⟨EFLM36Tree.T121.g978,[9,11,10,4,5,2,3,1,7,0,6,8,12]⟩,⟨EFLM36Tree.T121.g983,[9,11,10,4,5,2,6,3,7,0,1,8,12]⟩,⟨EFLM36Tree.T121.g983,[9,11,10,4,5,2,6,7,3,0,1,8,12]⟩,⟨EFLM36Tree.T121.g980,[9,11,10,4,5,2,6,1,7,0,3,8,12]⟩,⟨EFLM36Tree.T121.g978,[9,11,10,4,5,2,1,7,3,0,6,8,12]⟩,⟨EFLM36Tree.T121.g980,[9,11,10,4,5,2,1,7,6,0,3,8,12]⟩,⟨EFLM36Tree.T123.g995,[9,11,10,4,5,0,2,3,7,6,1,8,12]⟩,⟨EFLM36Tree.T123.g995,[9,11,10,4,5,0,2,7,3,6,1,8,12]⟩,⟨EFLM36Tree.T122.g990,[9,11,10,4,5,0,3,1,7,6,2,8,12]⟩,⟨EFLM36Tree.T123.g995,[9,11,10,4,5,0,7,2,3,6,1,8,12]⟩,⟨EFLM36Tree.T122.g990,[9,11,10,4,5,0,1,7,3,6,2,8,12]⟩,⟨EFLM36Tree.T123.g994,[9,11,10,4,5,0,6,2,3,1,7,8,12]⟩,⟨EFLM36Tree.T123.g998,[9,11,10,4,5,0,6,3,7,1,2,8,12]⟩,⟨EFLM36Tree.T123.g998,[9,11,10,4,5,0,6,7,3,1,2,8,12]⟩,⟨EFLM36Tree.T122.g992,[9,11,10,4,5,0,6,1,7,2,3,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,true,false,false,false,false,true,true,false,false]] 10 [21,21,20,18,18,18,17,17,16,0] [0,0,1,1,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N072
