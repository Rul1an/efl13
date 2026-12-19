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

namespace EFLM36Bulk.D001N073
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T116.g937,[9,11,10,4,5,0,6,2,3,1,7,8,12]⟩,⟨EFLM36Tree.T115.g935,[9,11,10,4,5,0,6,3,1,2,7,8,12]⟩,⟨EFLM36Tree.T128.g1034,[9,11,10,3,4,2,5,6,7,1,8,0,12]⟩,⟨EFLM36Tree.T115.g935,[9,11,10,4,5,0,6,1,3,2,7,8,12]⟩,⟨EFLM36Tree.T128.g1034,[9,11,10,3,4,2,5,7,6,1,8,0,12]⟩,⟨EFLM36Tree.T127.g1031,[9,11,10,3,4,2,5,1,7,6,8,0,12]⟩,⟨EFLM36Tree.T128.g1036,[9,11,10,3,4,1,5,6,2,7,0,8,12]⟩,⟨EFLM36Tree.T128.g1038,[9,11,10,3,4,1,5,7,6,2,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,true,false,true,false,false,true,false,false,false]] 10 [21,21,20,19,18,18,17,16,16,0] [0,0,1,0,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N073

namespace EFLM36Bulk.D001N074
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T117.g945,[9,11,10,3,4,1,5,6,2,7,8,0,12]⟩,⟨EFLM36Tree.T125.g1013,[9,11,10,2,3,1,4,5,7,0,6,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,true,false,true,true,false,false,false,false,false]] 10 [21,21,20,19,19,18,16,16,16,0] [0,0,1,0,0,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N074

namespace EFLM36Bulk.D001N075
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T115.g930,[9,11,10,4,5,6,1,2,3,0,7,8,12]⟩,⟨EFLM36Tree.T115.g930,[9,11,10,4,5,6,2,1,3,0,8,7,12]⟩,⟨EFLM36Tree.T126.g1023,[9,11,10,3,4,5,6,2,7,1,0,8,12]⟩,⟨EFLM36Tree.T115.g930,[9,11,10,4,5,6,2,3,1,0,8,7,12]⟩,⟨EFLM36Tree.T126.g1023,[9,11,10,3,4,5,6,7,2,1,0,8,12]⟩,⟨EFLM36Tree.T126.g1021,[9,11,10,3,4,5,6,1,7,2,0,8,12]⟩,⟨EFLM36Tree.T126.g1023,[9,11,10,3,4,5,7,6,2,1,0,8,12]⟩,⟨EFLM36Tree.T126.g1021,[9,11,10,3,4,5,1,7,6,2,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,true,true,false,false,false,true,false,false,false]] 10 [21,21,21,18,18,18,17,16,16,0] [0,0,0,1,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N075

namespace EFLM36Bulk.D001N076
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T116.g941,[9,11,10,3,4,5,6,1,2,7,8,0,12]⟩,⟨EFLM36Tree.T125.g1009,[9,11,10,2,3,4,5,1,7,0,6,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,true,true,true,false,false,false,false,false,false]] 10 [21,21,21,19,18,18,16,16,16,0] [0,0,0,0,1,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N076

namespace EFLM36Bulk.D001N078
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T139.g1123,[9,11,10,4,0,1,7,8,5,6,2,3,12]⟩,⟨EFLM36Tree.T138.g1118,[9,11,10,4,0,1,3,8,5,6,2,7,12]⟩,⟨EFLM36Tree.T139.g1122,[9,11,10,4,0,1,6,8,5,3,2,7,12]⟩,⟨EFLM36Tree.T139.g1122,[9,11,10,4,1,0,6,8,5,3,2,7,12]⟩,⟨EFLM36Tree.T139.g1121,[9,11,10,4,0,1,5,6,2,7,3,8,12]⟩,⟨EFLM36Tree.T138.g1118,[11,9,10,4,3,8,0,1,5,6,2,7,12]⟩,⟨EFLM36Tree.T138.g1115,[9,11,10,4,0,5,3,8,1,6,2,7,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,false,false,false,false,true,true,true,true,false]] 10 [22,20,20,18,18,17,17,17,17,0] [0,1,1,1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N078

namespace EFLM36Bulk.D001N079
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T123.g993,[11,9,10,5,2,3,4,0,6,1,7,8,12]⟩,⟨EFLM36Tree.T121.g982,[11,9,10,5,3,7,4,2,1,0,6,8,12]⟩,⟨EFLM36Tree.T123.g997,[11,9,10,5,3,7,4,0,1,6,2,8,12]⟩,⟨EFLM36Tree.T123.g996,[11,9,10,5,3,6,4,0,2,1,7,8,12]⟩,⟨EFLM36Tree.T123.g996,[11,9,10,5,3,6,4,0,1,7,2,8,12]⟩,⟨EFLM36Tree.T121.g982,[11,9,10,5,7,3,4,2,1,0,6,8,12]⟩,⟨EFLM36Tree.T123.g997,[11,9,10,5,7,3,4,0,1,6,2,8,12]⟩,⟨EFLM36Tree.T122.g985,[11,9,10,5,6,7,4,2,0,1,3,8,12]⟩,⟨EFLM36Tree.T124.g1001,[11,9,10,5,7,6,4,0,1,2,3,8,12]⟩,⟨EFLM36Tree.T123.g996,[11,9,10,5,6,3,4,0,2,1,7,8,12]⟩,⟨EFLM36Tree.T123.g996,[11,9,10,5,6,3,4,0,1,7,2,8,12]⟩,⟨EFLM36Tree.T124.g1001,[11,9,10,5,6,7,4,0,1,2,3,8,12]⟩,⟨EFLM36Tree.T121.g979,[11,9,10,5,1,7,4,2,3,0,6,8,12]⟩,⟨EFLM36Tree.T121.g979,[11,9,10,5,1,7,4,2,0,6,3,8,12]⟩,⟨EFLM36Tree.T122.g991,[11,9,10,5,1,7,4,0,6,2,3,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,false,false,true,false,true,true,true,false,false]] 10 [22,20,20,19,18,17,17,17,16,0] [0,1,1,0,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N079

namespace EFLM36Bulk.D001N080
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T115.g931,[11,9,10,6,1,3,4,5,2,0,7,8,12]⟩,⟨EFLM36Tree.T115.g931,[11,9,10,6,1,3,4,5,0,2,7,8,12]⟩,⟨EFLM36Tree.T126.g1022,[11,9,10,5,6,2,3,4,1,7,0,8,12]⟩,⟨EFLM36Tree.T115.g932,[11,9,10,6,2,3,4,5,0,1,8,7,12]⟩,⟨EFLM36Tree.T127.g1027,[11,9,10,5,6,7,3,4,1,2,0,8,12]⟩,⟨EFLM36Tree.T127.g1027,[11,9,10,5,7,6,3,4,1,2,0,8,12]⟩,⟨EFLM36Tree.T126.g1020,[11,9,10,5,1,7,3,4,6,2,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,false,false,true,true,true,true,false,false,false]] 10 [22,20,20,19,19,17,17,16,16,0] [0,1,1,0,0,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N080

namespace EFLM36Bulk.D001N081
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T121.g982,[9,11,10,5,4,2,3,7,1,0,6,8,12]⟩,⟨EFLM36Tree.T121.g982,[9,11,10,5,4,2,7,3,1,0,6,8,12]⟩,⟨EFLM36Tree.T122.g985,[9,11,10,5,4,2,6,7,0,1,3,8,12]⟩,⟨EFLM36Tree.T121.g979,[9,11,10,5,4,2,1,7,3,0,6,8,12]⟩,⟨EFLM36Tree.T121.g979,[9,11,10,5,4,2,1,7,0,6,3,8,12]⟩,⟨EFLM36Tree.T123.g993,[9,11,10,5,4,0,2,3,6,1,7,8,12]⟩,⟨EFLM36Tree.T123.g997,[9,11,10,5,4,0,3,7,6,1,2,8,12]⟩,⟨EFLM36Tree.T123.g997,[9,11,10,5,4,0,7,3,6,1,2,8,12]⟩,⟨EFLM36Tree.T122.g991,[9,11,10,5,4,0,1,7,6,2,3,8,12]⟩,⟨EFLM36Tree.T123.g996,[9,11,10,5,4,0,6,3,2,1,7,8,12]⟩,⟨EFLM36Tree.T123.g996,[9,11,10,5,4,0,6,3,1,7,2,8,12]⟩,⟨EFLM36Tree.T124.g1001,[9,11,10,5,4,0,6,7,1,2,3,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,true,true,false,false]] 10 [22,21,20,18,18,17,17,17,16,0] [0,0,1,1,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N081

namespace EFLM36Bulk.D001N082
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T116.g938,[9,11,10,5,4,0,6,3,2,1,7,8,12]⟩,⟨EFLM36Tree.T116.g938,[9,11,10,5,4,0,6,3,1,2,7,8,12]⟩,⟨EFLM36Tree.T127.g1032,[9,11,10,4,3,2,5,6,1,7,8,0,12]⟩,⟨EFLM36Tree.T115.g936,[9,11,10,5,4,0,6,1,2,3,7,8,12]⟩,⟨EFLM36Tree.T128.g1033,[9,11,10,4,3,2,5,7,1,6,8,0,12]⟩,⟨EFLM36Tree.T128.g1033,[11,9,10,4,5,7,3,2,1,6,8,0,12]⟩,⟨EFLM36Tree.T128.g1037,[9,11,10,4,3,1,5,7,6,2,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,true,false,true,false,true,true,false,false,false]] 10 [22,21,20,19,18,17,17,16,16,0] [0,0,1,0,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N082

namespace EFLM36Bulk.D001N083
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T116.g942,[11,9,10,5,6,2,3,4,1,8,7,0,12]⟩,⟨EFLM36Tree.T125.g1011,[11,9,10,4,5,7,2,3,1,0,6,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,true,false,true,true,true,false,false,false,false]] 10 [22,21,20,19,19,17,16,16,16,0] [0,0,1,0,0,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N083

namespace EFLM36Bulk.D001N084
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T115.g931,[9,11,10,6,4,5,1,3,2,0,7,8,12]⟩,⟨EFLM36Tree.T115.g931,[9,11,10,6,4,5,1,3,0,2,7,8,12]⟩,⟨EFLM36Tree.T126.g1022,[9,11,10,5,3,4,6,2,1,7,0,8,12]⟩,⟨EFLM36Tree.T115.g932,[9,11,10,6,4,5,2,3,0,1,8,7,12]⟩,⟨EFLM36Tree.T127.g1027,[9,11,10,5,3,4,6,7,1,2,0,8,12]⟩,⟨EFLM36Tree.T127.g1027,[9,11,10,5,3,4,7,6,1,2,0,8,12]⟩,⟨EFLM36Tree.T126.g1020,[9,11,10,5,3,4,1,7,6,2,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,true,true,false,false,true,true,false,false,false]] 10 [22,21,21,18,18,17,17,16,16,0] [0,0,0,1,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N084

namespace EFLM36Bulk.D001N085
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T116.g942,[9,11,10,5,3,4,6,2,1,8,7,0,12]⟩,⟨EFLM36Tree.T125.g1011,[9,11,10,4,2,3,5,7,1,0,6,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,true,true,true,false,true,false,false,false,false]] 10 [22,21,21,19,18,17,16,16,16,0] [0,0,0,0,1,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N085
