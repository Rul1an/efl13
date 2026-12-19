module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T115
public import EFL13.M36Tree.T116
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

namespace EFLM36Bulk.D001N044
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T115.g930,[10,11,9,4,5,6,0,2,3,1,7,8,12]⟩,⟨EFLM36Tree.T115.g930,[10,11,9,4,5,6,0,2,1,3,7,8,12]⟩,⟨EFLM36Tree.T126.g1021,[10,11,9,3,4,5,2,6,1,7,8,0,12]⟩,⟨EFLM36Tree.T115.g930,[10,11,9,4,5,6,0,1,2,3,7,8,12]⟩,⟨EFLM36Tree.T126.g1021,[10,11,9,3,4,5,2,1,7,6,8,0,12]⟩,⟨EFLM36Tree.T126.g1023,[10,11,9,3,4,5,1,7,6,2,0,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [21,21,21,20,18,18,18,16,16,0] [0,0,0,1,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N044

namespace EFLM36Bulk.D001N046
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T138.g1117,[10,9,11,4,1,2,3,0,5,6,7,8,12]⟩,⟨EFLM36Tree.T139.g1125,[10,9,11,4,2,3,5,0,1,7,8,6,12]⟩,⟨EFLM36Tree.T139.g1125,[10,9,11,4,2,5,3,0,1,7,8,6,12]⟩,⟨EFLM36Tree.T138.g1120,[10,9,11,4,2,5,6,0,1,7,3,8,12]⟩,⟨EFLM36Tree.T139.g1124,[10,9,11,4,3,2,7,0,1,8,5,6,12]⟩,⟨EFLM36Tree.T138.g1116,[10,9,11,4,2,1,6,0,5,7,3,8,12]⟩,⟨EFLM36Tree.T139.g1125,[10,9,11,4,5,2,3,0,1,7,8,6,12]⟩,⟨EFLM36Tree.T138.g1120,[10,9,11,4,5,2,6,0,1,7,3,8,12]⟩,⟨EFLM36Tree.T138.g1120,[10,9,11,4,5,6,2,0,1,7,3,8,12]⟩,⟨EFLM36Tree.T138.g1119,[10,9,11,4,5,2,7,0,1,6,3,8,12]⟩,⟨EFLM36Tree.T139.g1124,[10,9,11,4,2,7,3,0,1,8,5,6,12]⟩,⟨EFLM36Tree.T138.g1116,[10,9,11,4,1,6,2,0,5,7,3,8,12]⟩,⟨EFLM36Tree.T138.g1119,[10,9,11,4,2,7,5,0,1,6,3,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,false,true,true,true,false]] 10 [22,20,20,20,18,18,17,17,17,0] [0,1,1,1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N046

namespace EFLM36Bulk.D001N047
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T124.g1001,[10,9,11,4,2,3,1,5,0,7,6,8,12]⟩,⟨EFLM36Tree.T122.g991,[10,9,11,4,2,3,6,5,0,1,7,8,12]⟩,⟨EFLM36Tree.T124.g1001,[10,9,11,4,2,1,3,5,0,7,6,8,12]⟩,⟨EFLM36Tree.T122.g985,[10,9,11,4,3,0,1,5,2,6,7,8,12]⟩,⟨EFLM36Tree.T123.g997,[10,9,11,4,2,1,6,5,0,7,3,8,12]⟩,⟨EFLM36Tree.T122.g991,[10,9,11,4,2,6,3,5,0,1,7,8,12]⟩,⟨EFLM36Tree.T123.g997,[10,9,11,4,2,6,1,5,0,7,3,8,12]⟩,⟨EFLM36Tree.T121.g979,[10,9,11,4,3,0,6,5,2,1,7,8,12]⟩,⟨EFLM36Tree.T123.g996,[10,9,11,4,2,1,7,5,0,6,3,8,12]⟩,⟨EFLM36Tree.T124.g1001,[10,9,11,4,1,2,3,5,0,7,6,8,12]⟩,⟨EFLM36Tree.T122.g985,[10,9,11,4,0,3,1,5,2,6,7,8,12]⟩,⟨EFLM36Tree.T123.g997,[10,9,11,4,1,2,6,5,0,7,3,8,12]⟩,⟨EFLM36Tree.T122.g985,[10,9,11,4,0,1,3,5,2,6,7,8,12]⟩,⟨EFLM36Tree.T123.g997,[10,9,11,4,1,6,2,5,0,7,3,8,12]⟩,⟨EFLM36Tree.T121.g982,[10,9,11,4,1,0,6,5,2,7,3,8,12]⟩,⟨EFLM36Tree.T122.g991,[10,9,11,4,6,2,3,5,0,1,7,8,12]⟩,⟨EFLM36Tree.T123.g997,[10,9,11,4,6,2,1,5,0,7,3,8,12]⟩,⟨EFLM36Tree.T123.g997,[10,9,11,4,6,1,2,5,0,7,3,8,12]⟩,⟨EFLM36Tree.T123.g993,[10,9,11,4,6,1,7,5,0,2,3,8,12]⟩,⟨EFLM36Tree.T121.g979,[10,9,11,4,0,6,3,5,2,1,7,8,12]⟩,⟨EFLM36Tree.T123.g996,[10,9,11,4,1,7,2,5,0,6,3,8,12]⟩,⟨EFLM36Tree.T121.g982,[10,9,11,4,0,6,1,5,2,7,3,8,12]⟩,⟨EFLM36Tree.T123.g993,[10,9,11,4,1,7,6,5,0,2,3,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,true,false,false,false,false],[false,false,false,false,true,false,true,true,false,false]] 10 [22,20,20,20,19,18,17,17,16,0] [0,1,1,1,0,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N047

namespace EFLM36Bulk.D001N048
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T115.g933,[10,9,11,4,2,0,1,5,6,3,8,7,12]⟩,⟨EFLM36Tree.T115.g933,[10,9,11,4,0,2,1,5,6,3,7,8,12]⟩,⟨EFLM36Tree.T127.g1026,[10,9,11,3,6,2,1,4,5,7,0,8,12]⟩,⟨EFLM36Tree.T115.g933,[10,9,11,4,0,1,2,5,6,3,7,8,12]⟩,⟨EFLM36Tree.T127.g1026,[10,9,11,3,6,1,2,4,5,7,0,8,12]⟩,⟨EFLM36Tree.T127.g1025,[10,9,11,3,2,1,7,4,5,6,8,0,12]⟩,⟨EFLM36Tree.T127.g1026,[10,9,11,3,1,6,2,4,5,7,0,8,12]⟩,⟨EFLM36Tree.T127.g1025,[10,9,11,3,1,7,2,4,5,6,8,0,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,true,false,false,false,false],[false,false,false,false,true,true,true,false,false,false]] 10 [22,20,20,20,19,19,17,16,16,0] [0,1,1,1,0,0,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N048

namespace EFLM36Bulk.D001N049
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T124.g1006,[10,9,11,4,5,2,3,0,1,6,7,8,12]⟩,⟨EFLM36Tree.T122.g989,[10,9,11,4,5,2,3,0,6,1,7,8,12]⟩,⟨EFLM36Tree.T124.g1005,[10,9,11,4,5,3,1,2,0,7,6,8,12]⟩,⟨EFLM36Tree.T124.g1005,[10,9,11,4,5,3,1,0,2,7,6,8,12]⟩,⟨EFLM36Tree.T124.g1002,[10,11,9,5,4,3,6,1,7,0,2,8,12]⟩,⟨EFLM36Tree.T124.g1002,[10,9,11,4,5,3,6,0,2,1,7,8,12]⟩,⟨EFLM36Tree.T124.g1005,[10,11,9,5,4,3,1,7,6,0,2,8,12]⟩,⟨EFLM36Tree.T124.g1005,[10,9,11,4,5,1,3,2,0,7,6,8,12]⟩,⟨EFLM36Tree.T124.g1005,[10,9,11,4,5,1,3,0,2,7,6,8,12]⟩,⟨EFLM36Tree.T124.g1002,[10,11,9,5,4,6,3,1,7,0,2,8,12]⟩,⟨EFLM36Tree.T122.g988,[10,9,11,4,5,0,1,2,3,6,7,8,12]⟩,⟨EFLM36Tree.T124.g1004,[10,9,11,4,5,1,6,0,2,7,3,8,12]⟩,⟨EFLM36Tree.T124.g1002,[10,9,11,4,5,6,3,0,2,1,7,8,12]⟩,⟨EFLM36Tree.T124.g1005,[10,11,9,5,4,1,3,7,6,0,2,8,12]⟩,⟨EFLM36Tree.T124.g1004,[10,9,11,4,5,6,1,0,2,7,3,8,12]⟩,⟨EFLM36Tree.T122.g988,[10,11,9,5,4,0,1,6,7,2,3,8,12]⟩,⟨EFLM36Tree.T122.g987,[10,9,11,4,5,0,6,2,3,1,7,8,12]⟩,⟨EFLM36Tree.T124.g1003,[10,9,11,4,5,1,7,2,0,6,3,8,12]⟩,⟨EFLM36Tree.T124.g1003,[10,9,11,4,5,1,7,0,2,6,3,8,12]⟩,⟨EFLM36Tree.T122.g987,[10,11,9,5,4,0,6,1,7,2,3,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,true,false,false,false,false],[false,true,false,false,false,false,true,true,false,false]] 10 [22,21,20,20,18,18,17,17,16,0] [0,0,1,1,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N049

namespace EFLM36Bulk.D001N050
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T116.g938,[10,11,9,6,4,1,2,5,3,0,7,8,12]⟩,⟨EFLM36Tree.T116.g938,[10,9,11,4,6,1,2,5,0,3,7,8,12]⟩,⟨EFLM36Tree.T128.g1037,[10,9,11,3,5,6,2,4,1,7,0,8,12]⟩,⟨EFLM36Tree.T115.g936,[10,9,11,4,6,2,3,5,0,1,8,7,12]⟩,⟨EFLM36Tree.T128.g1033,[10,9,11,3,5,6,1,4,2,7,0,8,12]⟩,⟨EFLM36Tree.T128.g1033,[10,11,9,5,3,6,1,4,7,2,0,8,12]⟩,⟨EFLM36Tree.T128.g1033,[10,9,11,3,5,1,6,4,2,7,0,8,12]⟩,⟨EFLM36Tree.T128.g1033,[10,11,9,5,3,1,6,4,7,2,0,8,12]⟩,⟨EFLM36Tree.T127.g1032,[10,9,11,3,5,1,7,4,2,6,8,0,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,true,false,false,false,false],[false,true,false,false,true,false,true,false,false,false]] 10 [22,21,20,20,19,18,17,16,16,0] [0,0,1,1,0,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N050

namespace EFLM36Bulk.D001N051
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T116.g943,[10,9,11,3,6,1,2,4,5,7,8,0,12]⟩,⟨EFLM36Tree.T125.g1010,[10,9,11,2,5,1,7,3,4,0,6,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,true,false,false,false,false],[false,true,false,false,true,true,false,false,false,false]] 10 [22,21,20,20,19,19,16,16,16,0] [0,0,1,1,0,0,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N051

namespace EFLM36Bulk.D001N052
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T116.g937,[10,11,9,6,4,5,1,2,3,0,7,8,12]⟩,⟨EFLM36Tree.T115.g935,[10,11,9,6,4,5,2,1,3,0,8,7,12]⟩,⟨EFLM36Tree.T128.g1038,[10,11,9,5,3,4,2,6,7,1,8,0,12]⟩,⟨EFLM36Tree.T115.g935,[10,11,9,6,4,5,2,3,1,0,8,7,12]⟩,⟨EFLM36Tree.T128.g1038,[10,11,9,5,3,4,2,7,6,1,8,0,12]⟩,⟨EFLM36Tree.T127.g1031,[10,11,9,5,3,4,6,1,7,2,0,8,12]⟩,⟨EFLM36Tree.T128.g1036,[10,11,9,5,3,4,7,6,2,1,0,8,12]⟩,⟨EFLM36Tree.T128.g1034,[10,11,9,5,3,4,1,7,6,2,0,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,true,false,false,false,false],[false,true,true,false,false,false,true,false,false,false]] 10 [22,21,21,20,18,18,17,16,16,0] [0,0,0,1,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N052

namespace EFLM36Bulk.D001N053
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T116.g942,[10,11,9,6,3,4,1,5,2,7,8,0,12]⟩,⟨EFLM36Tree.T125.g1011,[10,11,9,5,2,3,1,4,7,0,6,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,true,false,false,false,false],[false,true,true,false,true,false,false,false,false,false]] 10 [22,21,21,20,19,18,16,16,16,0] [0,0,0,1,0,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N053

namespace EFLM36Bulk.D001N054
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T116.g941,[10,11,9,6,3,4,5,1,2,7,8,0,12]⟩,⟨EFLM36Tree.T125.g1009,[10,11,9,5,2,3,4,1,7,0,6,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false]] 10 [22,21,21,21,18,18,16,16,16,0] [0,0,0,0,1,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N054

namespace EFLM36Bulk.D001N056
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T122.g992,[10,9,11,4,5,2,3,0,6,1,7,8,12]⟩,⟨EFLM36Tree.T121.g980,[10,9,11,4,5,3,0,2,6,1,7,8,12]⟩,⟨EFLM36Tree.T123.g998,[10,9,11,4,5,2,1,0,7,6,3,8,12]⟩,⟨EFLM36Tree.T122.g990,[10,9,11,4,5,2,6,0,3,1,7,8,12]⟩,⟨EFLM36Tree.T122.g990,[10,9,11,4,5,2,6,0,1,7,3,8,12]⟩,⟨EFLM36Tree.T121.g980,[10,9,11,4,5,0,3,2,6,1,7,8,12]⟩,⟨EFLM36Tree.T123.g998,[10,9,11,4,5,1,2,0,7,6,3,8,12]⟩,⟨EFLM36Tree.T121.g983,[10,9,11,4,5,0,1,2,6,7,3,8,12]⟩,⟨EFLM36Tree.T123.g995,[10,9,11,4,5,1,6,0,7,2,3,8,12]⟩,⟨EFLM36Tree.T122.g990,[10,9,11,4,5,6,2,0,3,1,7,8,12]⟩,⟨EFLM36Tree.T122.g990,[10,9,11,4,5,6,2,0,1,7,3,8,12]⟩,⟨EFLM36Tree.T123.g995,[10,9,11,4,5,6,1,0,7,2,3,8,12]⟩,⟨EFLM36Tree.T121.g978,[10,9,11,4,5,0,6,2,3,1,7,8,12]⟩,⟨EFLM36Tree.T121.g978,[10,9,11,4,5,0,6,2,1,7,3,8,12]⟩,⟨EFLM36Tree.T123.g994,[10,9,11,4,5,1,7,0,6,2,3,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false]] 10 [22,22,20,20,18,17,17,17,16,0] [0,0,1,1,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N056

namespace EFLM36Bulk.D001N057
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T115.g931,[10,9,11,4,5,0,2,6,3,1,7,8,12]⟩,⟨EFLM36Tree.T115.g931,[10,9,11,4,5,0,2,6,1,3,7,8,12]⟩,⟨EFLM36Tree.T126.g1020,[10,9,11,3,4,6,2,5,1,7,0,8,12]⟩,⟨EFLM36Tree.T115.g932,[10,9,11,4,5,0,1,6,2,3,7,8,12]⟩,⟨EFLM36Tree.T127.g1027,[10,9,11,3,4,2,1,5,7,6,8,0,12]⟩,⟨EFLM36Tree.T127.g1027,[10,9,11,3,4,1,2,5,7,6,8,0,12]⟩,⟨EFLM36Tree.T126.g1022,[10,9,11,3,4,1,7,5,6,2,0,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false]] 10 [22,22,20,20,19,17,17,16,16,0] [0,0,1,1,0,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N057
