module
public import EFL13.M36Bulk.H06B001
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T128
public import EFL13.M36Tree.T129
public import EFL13.M36Tree.T130
public import EFL13.M36Tree.T142
public import EFL13.M36Tree.T143
public import EFL13.M36Tree.T147
public import EFL13.M36Tree.T148
public import EFL13.M36Tree.T150
public import EFL13.M36Tree.T151
public import EFL13.M36Tree.T156
public import EFL13.M36Tree.T157
public import EFL13.M36Tree.T158
public import EFL13.M36Tree.T160
public import EFL13.M36Tree.T161
public import EFL13.M36Tree.T162
@[expose] public section

namespace EFLM36Bulk.D000N079
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T150.g1212,[11,12,6,1,2,3,7,4,5,8,9,0,10]⟩,⟨EFLM36Tree.T150.g1212,[11,12,6,1,2,3,4,7,5,8,9,10,0]⟩,⟨EFLM36Tree.T150.g1210,[11,12,6,4,2,3,7,1,5,10,9,0,8]⟩,⟨EFLM36Tree.T150.g1212,[11,12,6,1,2,3,4,5,7,8,9,10,0]⟩,⟨EFLM36Tree.T150.g1210,[11,12,6,4,2,3,7,5,1,10,9,0,8]⟩,⟨EFLM36Tree.T147.g1190,[11,12,6,2,4,5,3,0,7,8,10,9,1]⟩,⟨EFLM36Tree.T150.g1210,[11,12,6,4,2,3,5,7,1,10,9,0,8]⟩,⟨EFLM36Tree.T147.g1190,[11,12,6,2,4,5,0,7,3,8,10,9,1]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false]] 7 [144,144,144,132,131,128,128] [1,1,1,1,0,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N079

namespace EFLM36Bulk.D000N080
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T150.g1212,[11,12,6,2,1,3,7,4,5,9,8,0,10]⟩,⟨EFLM36Tree.T150.g1212,[11,12,6,2,1,3,4,7,5,9,8,10,0]⟩,⟨EFLM36Tree.T150.g1210,[11,12,6,2,4,3,7,1,5,9,10,0,8]⟩,⟨EFLM36Tree.T150.g1212,[11,12,6,2,1,3,4,5,7,9,8,10,0]⟩,⟨EFLM36Tree.T150.g1210,[11,12,6,2,4,3,7,5,1,9,10,0,8]⟩,⟨EFLM36Tree.T147.g1190,[11,12,6,4,2,5,3,0,7,10,8,9,1]⟩,⟨EFLM36Tree.T150.g1210,[11,12,6,2,4,3,5,7,1,9,10,0,8]⟩,⟨EFLM36Tree.T147.g1190,[11,12,6,4,2,5,0,7,3,10,8,9,1]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false]] 7 [144,144,144,133,130,128,128] [1,1,1,0,1,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N080

namespace EFLM36Bulk.D000N081
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T157.g1267,[11,12,5,3,4,2,8,7,6,9,10,1,0]⟩,⟨EFLM36Tree.T157.g1267,[11,12,5,3,4,2,8,6,7,9,10,0,1]⟩,⟨EFLM36Tree.T157.g1266,[11,12,5,3,6,2,8,7,4,9,0,1,10]⟩,⟨EFLM36Tree.T147.g1192,[12,11,6,2,3,7,0,4,5,8,9,10,1]⟩,⟨EFLM36Tree.T148.g1193,[11,12,6,2,4,0,7,3,5,8,10,9,1]⟩,⟨EFLM36Tree.T148.g1193,[11,12,6,4,2,0,7,3,5,10,8,9,1]⟩,⟨EFLM36Tree.T148.g1193,[11,12,6,2,4,0,7,5,3,8,10,9,1]⟩,⟨EFLM36Tree.T148.g1193,[11,12,6,4,2,0,7,5,3,10,8,9,1]⟩,⟨EFLM36Tree.T156.g1261,[11,12,5,6,4,1,7,2,8,0,10,9,3]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false]] 7 [145,144,144,132,130,128,128] [0,1,1,1,1,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N081

namespace EFLM36Bulk.D000N100
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false]] 7 [144,144,136,132,130,129,128] [1,1,1,1,1,1,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true],[false,false,false,false,true,false],[false,false,false,true,false,false],[false,false,true,false,false,false],[false,true,false,false,false,false],[true,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N101.done,EFLM36Bulk.D000N102.done,EFLM36Bulk.D000N103.done,EFLM36Bulk.D000N104.done,EFLM36Bulk.D000N105.done,EFLM36Bulk.D000N106.done,True.intro⟩
end EFLM36Bulk.D000N100

namespace EFLM36Bulk.D000N107
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T162.g1305,[11,12,2,3,4,5,7,6,8,9,10,1,0]⟩,⟨EFLM36Tree.T162.g1305,[11,12,2,3,4,5,6,7,8,9,10,0,1]⟩,⟨EFLM36Tree.T161.g1303,[11,12,2,6,4,5,7,3,8,0,10,1,9]⟩,⟨EFLM36Tree.T151.g1219,[12,11,1,2,6,5,3,4,7,8,10,9,0]⟩,⟨EFLM36Tree.T151.g1220,[11,12,1,3,5,6,2,4,7,9,10,8,0]⟩,⟨EFLM36Tree.T151.g1220,[11,12,3,1,5,6,2,4,9,7,10,8,0]⟩,⟨EFLM36Tree.T151.g1220,[11,12,1,3,5,6,4,2,7,9,10,8,0]⟩,⟨EFLM36Tree.T151.g1220,[11,12,3,1,5,6,4,2,9,7,10,8,0]⟩,⟨EFLM36Tree.T160.g1296,[12,11,6,3,5,4,1,7,0,9,10,8,2]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false]] 7 [144,144,136,132,131,128,128] [1,1,1,1,0,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N107

namespace EFLM36Bulk.D000N108
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T162.g1305,[11,12,2,4,3,5,7,6,8,10,9,1,0]⟩,⟨EFLM36Tree.T162.g1305,[11,12,2,4,3,5,6,7,8,10,9,0,1]⟩,⟨EFLM36Tree.T161.g1303,[11,12,2,4,6,5,7,3,8,10,0,1,9]⟩,⟨EFLM36Tree.T151.g1219,[12,11,1,6,2,5,3,4,7,10,8,9,0]⟩,⟨EFLM36Tree.T151.g1220,[11,12,1,3,5,4,2,6,7,9,10,8,0]⟩,⟨EFLM36Tree.T151.g1220,[11,12,3,5,1,6,2,4,9,10,7,8,0]⟩,⟨EFLM36Tree.T151.g1220,[11,12,1,3,5,4,6,2,7,9,10,8,0]⟩,⟨EFLM36Tree.T151.g1220,[11,12,3,5,1,6,4,2,9,10,7,8,0]⟩,⟨EFLM36Tree.T160.g1296,[12,11,6,5,3,4,1,7,0,10,9,8,2]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false]] 7 [144,144,136,133,130,128,128] [1,1,1,0,1,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N108

namespace EFLM36Bulk.D000N109
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T162.g1305,[11,12,4,2,3,5,7,6,10,8,9,1,0]⟩,⟨EFLM36Tree.T162.g1305,[11,12,4,2,3,5,6,7,10,8,9,0,1]⟩,⟨EFLM36Tree.T161.g1303,[11,12,4,2,6,5,7,3,10,8,0,1,9]⟩,⟨EFLM36Tree.T151.g1219,[12,11,6,1,2,5,3,4,10,7,8,9,0]⟩,⟨EFLM36Tree.T151.g1220,[11,12,3,1,5,4,2,6,9,7,10,8,0]⟩,⟨EFLM36Tree.T151.g1220,[11,12,3,5,1,4,2,6,9,10,7,8,0]⟩,⟨EFLM36Tree.T151.g1220,[11,12,3,1,5,4,6,2,9,7,10,8,0]⟩,⟨EFLM36Tree.T151.g1220,[11,12,3,5,1,4,6,2,9,10,7,8,0]⟩,⟨EFLM36Tree.T160.g1296,[12,11,5,6,3,4,1,7,10,0,9,8,2]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false]] 7 [144,144,137,132,130,128,128] [1,1,0,1,1,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N109

namespace EFLM36Bulk.D000N110
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T158.g1273,[12,11,3,4,6,1,7,5,8,9,0,10,2]⟩,⟨EFLM36Tree.T158.g1273,[12,11,3,6,4,1,7,5,8,0,9,10,2]⟩,⟨EFLM36Tree.T158.g1274,[12,11,4,6,5,1,7,3,9,0,10,8,2]⟩,⟨EFLM36Tree.T158.g1273,[12,11,6,3,4,1,7,5,0,8,9,10,2]⟩,⟨EFLM36Tree.T158.g1274,[12,11,6,4,5,1,7,3,0,9,10,8,2]⟩,⟨EFLM36Tree.T158.g1274,[12,11,6,5,4,1,7,3,0,10,9,8,2]⟩,⟨EFLM36Tree.T160.g1296,[12,11,6,3,5,1,7,4,0,9,10,8,2]⟩,⟨EFLM36Tree.T160.g1296,[12,11,6,5,3,1,7,4,0,10,9,8,2]⟩,⟨EFLM36Tree.T160.g1296,[12,11,5,6,3,1,7,4,10,0,9,8,2]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false]] 7 [145,144,136,132,130,128,128] [0,1,1,1,1,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N110

namespace EFLM36Bulk.D001N109
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T128.g1040,[9,11,10,5,1,3,4,2,0,6,7,8,12]⟩,⟨EFLM36Tree.T129.g1042,[9,11,10,5,1,3,4,6,0,2,7,8,12]⟩,⟨EFLM36Tree.T128.g1040,[9,11,10,5,1,3,2,4,0,6,7,8,12]⟩,⟨EFLM36Tree.T129.g1042,[9,11,10,5,3,1,4,6,0,2,8,7,12]⟩,⟨EFLM36Tree.T129.g1042,[9,11,10,5,1,3,6,4,0,2,7,8,12]⟩,⟨EFLM36Tree.T129.g1042,[9,11,10,5,3,1,6,4,0,2,8,7,12]⟩,⟨EFLM36Tree.T142.g1147,[9,11,10,4,5,3,6,7,1,2,0,8,12]⟩,⟨EFLM36Tree.T128.g1039,[9,11,10,5,1,3,0,6,4,2,7,8,12]⟩,⟨EFLM36Tree.T128.g1039,[9,11,10,5,1,3,0,6,2,4,7,8,12]⟩,⟨EFLM36Tree.T142.g1145,[9,11,10,4,5,3,2,7,1,6,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false]] 7 [144,144,136,136,130,129,0] [1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N109

namespace EFLM36Bulk.D001N110
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T129.g1045,[9,11,10,5,1,2,3,4,0,6,7,8,12]⟩,⟨EFLM36Tree.T129.g1047,[9,11,10,5,1,2,4,6,0,3,7,8,12]⟩,⟨EFLM36Tree.T129.g1047,[9,11,10,5,1,2,6,4,0,3,7,8,12]⟩,⟨EFLM36Tree.T129.g1044,[9,11,10,5,1,2,0,6,3,4,7,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false]] 7 [144,144,136,136,131,128,0] [1,1,1,1,0,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N110

namespace EFLM36Bulk.D001N111
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T130.g1052,[9,11,10,5,1,0,3,4,6,2,7,8,12]⟩,⟨EFLM36Tree.T130.g1050,[9,11,10,5,1,0,4,2,6,3,7,8,12]⟩,⟨EFLM36Tree.T143.g1156,[9,11,10,4,3,1,5,7,6,2,8,0,12]⟩,⟨EFLM36Tree.T130.g1050,[9,11,10,5,1,0,2,4,6,3,7,8,12]⟩,⟨EFLM36Tree.T143.g1156,[9,11,10,4,3,1,7,5,6,2,8,0,12]⟩,⟨EFLM36Tree.T142.g1151,[9,11,10,4,3,1,2,7,6,5,8,0,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false]] 7 [144,144,137,136,130,128,0] [1,1,0,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N111

namespace EFLM36Bulk.D001N112
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T129.g1042,[10,11,9,5,2,0,6,4,3,1,7,8,12]⟩,⟨EFLM36Tree.T129.g1042,[10,11,9,5,2,0,6,4,1,3,7,8,12]⟩,⟨EFLM36Tree.T143.g1155,[9,11,10,4,3,1,6,5,2,7,8,0,12]⟩,⟨EFLM36Tree.T129.g1047,[10,11,9,5,3,0,6,4,1,2,8,7,12]⟩,⟨EFLM36Tree.T143.g1157,[9,11,10,4,3,1,6,7,2,5,8,0,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false]] 7 [145,144,136,136,130,128,0] [0,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N112
