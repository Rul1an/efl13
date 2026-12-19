module
public import EFL13.M36Bulk.H07B002
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T148
public import EFL13.M36Tree.T149
public import EFL13.M36Tree.T150
public import EFL13.M36Tree.T151
public import EFL13.M36Tree.T152
public import EFL13.M36Tree.T154
public import EFL13.M36Tree.T156
public import EFL13.M36Tree.T157
public import EFL13.M36Tree.T158
public import EFL13.M36Tree.T159
public import EFL13.M36Tree.T160
public import EFL13.M36Tree.T161
public import EFL13.M36Tree.T162
public import EFL13.M36Tree.T163
@[expose] public section

namespace EFLM36Bulk.D000N090
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T148.g1199,[12,11,5,6,2,3,7,4,8,9,0,10,1]⟩,⟨EFLM36Tree.T148.g1200,[11,12,5,6,2,4,3,7,8,10,9,0,1]⟩,⟨EFLM36Tree.T148.g1200,[11,12,5,6,2,4,7,3,8,10,0,9,1]⟩,⟨EFLM36Tree.T148.g1200,[11,12,5,6,4,2,3,7,10,8,9,0,1]⟩,⟨EFLM36Tree.T148.g1200,[11,12,5,6,4,2,7,3,10,8,0,9,1]⟩,⟨EFLM36Tree.T148.g1199,[11,12,5,6,7,4,2,3,0,10,8,9,1]⟩,⟨EFLM36Tree.T150.g1215,[12,11,5,6,7,2,3,4,0,9,10,8,1]⟩,⟨EFLM36Tree.T150.g1216,[12,11,5,6,7,4,2,3,0,10,9,8,1]⟩,⟨EFLM36Tree.T150.g1216,[12,11,5,6,4,7,2,3,10,0,9,8,1]⟩,⟨EFLM36Tree.T150.g1216,[12,11,5,6,7,4,3,2,0,10,9,8,1]⟩,⟨EFLM36Tree.T149.g1206,[11,12,5,6,1,3,4,2,9,10,0,7,8]⟩,⟨EFLM36Tree.T150.g1216,[12,11,5,6,4,7,3,2,10,0,9,8,1]⟩,⟨EFLM36Tree.T149.g1206,[11,12,5,6,1,3,2,4,9,10,0,7,8]⟩,⟨EFLM36Tree.T148.g1195,[11,12,5,6,3,4,0,7,9,10,1,2,8]⟩,⟨EFLM36Tree.T154.g1247,[11,12,4,5,7,3,2,8,1,10,0,6,9]⟩,⟨EFLM36Tree.T150.g1215,[11,12,5,6,3,4,7,2,10,0,9,8,1]⟩,⟨EFLM36Tree.T149.g1207,[11,12,5,6,1,2,3,4,9,10,0,7,8]⟩,⟨EFLM36Tree.T149.g1202,[11,12,5,6,3,4,0,7,10,1,8,9,2]⟩,⟨EFLM36Tree.T148.g1196,[11,12,5,6,3,0,7,4,9,10,1,2,8]⟩,⟨EFLM36Tree.T154.g1248,[11,12,4,5,3,2,8,7,10,1,0,6,9]⟩,⟨EFLM36Tree.T149.g1203,[11,12,5,6,3,0,7,4,10,1,8,9,2]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,true,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false]] 8 [80,72,72,65,64,64,64,64] [1,1,1,1,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N090

namespace EFLM36Bulk.D000N091
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T148.g1196,[11,12,5,6,0,3,7,4,9,10,1,2,8]⟩,⟨EFLM36Tree.T154.g1248,[11,12,4,5,2,3,8,7,10,1,0,6,9]⟩,⟨EFLM36Tree.T149.g1203,[11,12,5,6,0,3,7,4,10,1,8,9,2]⟩,⟨EFLM36Tree.T156.g1258,[11,12,4,5,1,2,7,8,0,6,9,10,3]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,true,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,true,false,false,false,false,false,false]] 8 [80,73,72,64,64,64,64,64] [1,0,1,2,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N091

namespace EFLM36Bulk.D000N092
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T148.g1195,[12,11,5,6,0,7,3,4,9,10,1,2,8]⟩,⟨EFLM36Tree.T154.g1247,[12,11,4,5,2,8,7,3,1,10,0,6,9]⟩,⟨EFLM36Tree.T149.g1202,[12,11,5,6,0,7,3,4,10,1,8,9,2]⟩,⟨EFLM36Tree.T156.g1257,[11,12,4,5,1,7,2,8,0,6,9,10,3]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,true,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,72,72,64,64,64,64,64] [0,1,1,2,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N092

namespace EFLM36Bulk.D000N099
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false]] 8 [72,72,72,68,66,65,64,64] [1,1,1,1,1,1,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false],[false,false,false,false,true,false,false],[false,false,false,true,false,false,false],[false,false,true,false,false,false,false],[true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N100.done,EFLM36Bulk.D000N107.done,EFLM36Bulk.D000N108.done,EFLM36Bulk.D000N109.done,EFLM36Bulk.D000N110.done,True.intro⟩
end EFLM36Bulk.D000N099

namespace EFLM36Bulk.D000N111
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T161.g1304,[11,12,2,4,5,7,3,6,8,10,1,9,0]⟩,⟨EFLM36Tree.T161.g1304,[11,12,2,4,5,7,6,3,8,10,1,0,9]⟩,⟨EFLM36Tree.T161.g1304,[11,12,2,4,5,6,7,3,8,10,0,1,9]⟩,⟨EFLM36Tree.T151.g1221,[11,12,1,3,4,2,5,6,7,9,8,10,0]⟩,⟨EFLM36Tree.T151.g1221,[11,12,1,3,4,5,2,6,7,9,10,8,0]⟩,⟨EFLM36Tree.T151.g1219,[11,12,5,3,4,1,2,6,10,9,7,8,0]⟩,⟨EFLM36Tree.T151.g1221,[11,12,1,3,4,5,6,2,7,9,10,8,0]⟩,⟨EFLM36Tree.T151.g1219,[11,12,5,3,4,1,6,2,10,9,7,8,0]⟩,⟨EFLM36Tree.T161.g1298,[12,11,6,4,5,3,1,7,0,10,9,8,2]⟩,⟨EFLM36Tree.T151.g1219,[11,12,5,3,4,6,1,2,10,9,7,8,0]⟩,⟨EFLM36Tree.T159.g1282,[12,11,3,4,5,2,1,7,9,10,0,6,8]⟩,⟨EFLM36Tree.T161.g1298,[12,11,6,4,5,1,7,3,0,10,9,8,2]⟩,⟨EFLM36Tree.T159.g1282,[12,11,3,4,5,1,7,2,9,10,0,6,8]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,true,false,false,false]] 8 [72,72,72,68,67,64,64,64] [1,1,1,1,0,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N111

namespace EFLM36Bulk.D000N112
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T161.g1304,[11,12,4,2,5,7,3,6,10,8,1,9,0]⟩,⟨EFLM36Tree.T161.g1304,[11,12,4,2,5,7,6,3,10,8,1,0,9]⟩,⟨EFLM36Tree.T161.g1304,[11,12,4,2,5,6,7,3,10,8,0,1,9]⟩,⟨EFLM36Tree.T151.g1221,[11,12,3,1,4,2,5,6,9,7,8,10,0]⟩,⟨EFLM36Tree.T151.g1221,[11,12,3,1,4,5,2,6,9,7,10,8,0]⟩,⟨EFLM36Tree.T151.g1219,[11,12,3,5,4,1,2,6,9,10,7,8,0]⟩,⟨EFLM36Tree.T151.g1221,[11,12,3,1,4,5,6,2,9,7,10,8,0]⟩,⟨EFLM36Tree.T151.g1219,[11,12,3,5,4,1,6,2,9,10,7,8,0]⟩,⟨EFLM36Tree.T161.g1298,[12,11,4,6,5,3,1,7,10,0,9,8,2]⟩,⟨EFLM36Tree.T151.g1219,[11,12,3,5,4,6,1,2,9,10,7,8,0]⟩,⟨EFLM36Tree.T159.g1282,[12,11,4,3,5,2,1,7,10,9,0,6,8]⟩,⟨EFLM36Tree.T161.g1298,[12,11,4,6,5,1,7,3,10,0,9,8,2]⟩,⟨EFLM36Tree.T159.g1282,[12,11,4,3,5,1,7,2,10,9,0,6,8]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false]] 8 [72,72,72,69,66,64,64,64] [1,1,1,0,1,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N112

namespace EFLM36Bulk.D000N113
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T158.g1276,[11,12,3,4,1,7,6,5,8,9,0,10,2]⟩,⟨EFLM36Tree.T158.g1275,[11,12,3,5,1,7,4,6,8,10,9,0,2]⟩,⟨EFLM36Tree.T158.g1275,[11,12,3,5,1,7,6,4,8,10,0,9,2]⟩,⟨EFLM36Tree.T158.g1275,[11,12,5,3,1,7,4,6,10,8,9,0,2]⟩,⟨EFLM36Tree.T158.g1275,[11,12,5,3,1,7,6,4,10,8,0,9,2]⟩,⟨EFLM36Tree.T158.g1276,[12,11,6,5,7,1,3,4,0,10,8,9,2]⟩,⟨EFLM36Tree.T161.g1297,[12,11,6,3,7,1,4,5,0,9,10,8,2]⟩,⟨EFLM36Tree.T161.g1299,[11,12,3,4,1,7,6,5,9,10,0,2,8]⟩,⟨EFLM36Tree.T161.g1299,[11,12,4,3,1,7,6,5,10,9,0,2,8]⟩,⟨EFLM36Tree.T161.g1299,[11,12,3,4,1,7,5,6,9,10,0,2,8]⟩,⟨EFLM36Tree.T159.g1283,[11,12,2,4,1,7,5,3,9,10,0,6,8]⟩,⟨EFLM36Tree.T161.g1299,[11,12,4,3,1,7,5,6,10,9,0,2,8]⟩,⟨EFLM36Tree.T159.g1283,[11,12,2,4,1,7,3,5,9,10,0,6,8]⟩,⟨EFLM36Tree.T157.g1269,[12,11,4,5,7,1,0,6,9,10,2,3,8]⟩,⟨EFLM36Tree.T163.g1315,[12,11,6,4,8,3,2,7,1,10,0,5,9]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false]] 8 [73,72,72,68,66,64,64,64] [0,1,1,1,1,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N113

namespace EFLM36Bulk.D000N123
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T158.g1274,[11,12,1,7,3,4,6,5,8,9,0,10,2]⟩,⟨EFLM36Tree.T158.g1274,[11,12,1,7,3,6,4,5,8,0,9,10,2]⟩,⟨EFLM36Tree.T158.g1274,[11,12,1,7,3,6,5,4,8,0,10,9,2]⟩,⟨EFLM36Tree.T158.g1273,[11,12,1,7,5,3,4,6,10,8,9,0,2]⟩,⟨EFLM36Tree.T158.g1273,[11,12,1,7,5,3,6,4,10,8,0,9,2]⟩,⟨EFLM36Tree.T158.g1273,[11,12,1,7,5,6,3,4,10,0,8,9,2]⟩,⟨EFLM36Tree.T161.g1298,[11,12,1,7,3,6,4,5,9,0,10,2,8]⟩,⟨EFLM36Tree.T161.g1298,[11,12,1,7,3,4,6,5,9,10,0,2,8]⟩,⟨EFLM36Tree.T160.g1296,[11,12,1,7,4,6,3,5,10,0,9,8,2]⟩,⟨EFLM36Tree.T161.g1298,[11,12,1,7,3,4,5,6,9,10,0,2,8]⟩,⟨EFLM36Tree.T159.g1282,[11,12,1,7,2,4,5,3,9,10,0,6,8]⟩,⟨EFLM36Tree.T160.g1296,[11,12,1,7,4,6,5,3,10,0,9,8,2]⟩,⟨EFLM36Tree.T159.g1282,[11,12,1,7,2,4,3,5,9,10,0,6,8]⟩,⟨EFLM36Tree.T157.g1268,[11,12,0,6,4,5,1,7,9,10,2,3,8]⟩,⟨EFLM36Tree.T163.g1314,[11,12,2,7,4,6,3,8,10,1,0,5,9]⟩,⟨EFLM36Tree.T160.g1296,[11,12,1,7,4,5,6,3,10,0,9,8,2]⟩,⟨EFLM36Tree.T159.g1282,[11,12,1,7,2,3,4,5,9,10,0,6,8]⟩,⟨EFLM36Tree.T158.g1277,[11,12,0,6,4,5,1,7,10,2,8,9,3]⟩,⟨EFLM36Tree.T157.g1268,[11,12,0,6,4,1,7,5,9,10,2,3,8]⟩,⟨EFLM36Tree.T163.g1314,[11,12,2,7,4,3,8,6,10,1,0,5,9]⟩,⟨EFLM36Tree.T158.g1277,[11,12,0,6,4,1,7,5,10,2,8,9,3]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false]] 8 [72,72,72,65,64,64,64,64] [1,1,1,1,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N123

namespace EFLM36Bulk.D000N124
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T157.g1269,[11,12,0,6,1,7,4,5,9,10,2,3,8]⟩,⟨EFLM36Tree.T163.g1315,[11,12,2,7,3,8,6,4,1,10,0,5,9]⟩,⟨EFLM36Tree.T158.g1278,[11,12,0,6,1,7,4,5,10,2,8,9,3]⟩,⟨EFLM36Tree.T163.g1317,[11,12,1,6,2,7,3,8,0,5,9,10,4]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [73,72,72,64,64,64,64,64] [0,1,1,2,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N124

namespace EFLM36Bulk.D000N128
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T151.g1222,[11,12,6,1,4,5,2,7,9,10,8,0,3]⟩,⟨EFLM36Tree.T151.g1222,[11,12,6,1,4,2,5,7,9,8,10,0,3]⟩,⟨EFLM36Tree.T162.g1306,[11,12,5,6,4,7,3,0,10,1,9,8,2]⟩,⟨EFLM36Tree.T151.g1223,[11,12,6,1,2,4,5,7,8,9,10,0,3]⟩,⟨EFLM36Tree.T162.g1307,[12,11,5,6,7,4,3,0,1,10,9,8,2]⟩,⟨EFLM36Tree.T162.g1307,[12,11,5,6,7,3,4,0,1,9,10,8,2]⟩,⟨EFLM36Tree.T162.g1307,[12,11,5,7,6,4,3,1,0,10,9,8,2]⟩,⟨EFLM36Tree.T162.g1307,[12,11,5,7,6,3,4,1,0,9,10,8,2]⟩,⟨EFLM36Tree.T162.g1306,[12,11,5,7,3,6,4,1,9,0,10,8,2]⟩,⟨EFLM36Tree.T151.g1224,[12,11,6,2,3,4,5,8,9,10,0,1,7]⟩,⟨EFLM36Tree.T160.g1289,[12,11,5,7,2,3,4,1,9,10,0,6,8]⟩,⟨EFLM36Tree.T152.g1225,[11,12,6,2,4,3,5,8,10,9,0,1,7]⟩,⟨EFLM36Tree.T160.g1290,[11,12,5,2,3,7,4,9,10,1,0,6,8]⟩,⟨EFLM36Tree.T152.g1225,[11,12,6,4,2,3,5,10,8,9,0,1,7]⟩,⟨EFLM36Tree.T160.g1290,[11,12,5,3,2,7,4,10,9,1,0,6,8]⟩,⟨EFLM36Tree.T152.g1225,[11,12,6,2,4,5,3,8,10,9,0,1,7]⟩,⟨EFLM36Tree.T160.g1290,[11,12,5,2,3,4,7,9,10,1,0,6,8]⟩,⟨EFLM36Tree.T152.g1229,[11,12,6,2,4,5,3,9,10,0,7,8,1]⟩,⟨EFLM36Tree.T152.g1225,[11,12,6,4,2,5,3,10,8,9,0,1,7]⟩,⟨EFLM36Tree.T160.g1290,[11,12,5,3,2,4,7,10,9,1,0,6,8]⟩,⟨EFLM36Tree.T152.g1229,[11,12,6,2,4,3,5,9,10,0,7,8,1]⟩,⟨EFLM36Tree.T161.g1301,[11,12,5,4,6,1,7,10,0,3,8,9,2]⟩,⟨EFLM36Tree.T159.g1285,[11,12,5,3,4,1,7,9,10,2,0,6,8]⟩,⟨EFLM36Tree.T158.g1280,[11,12,5,6,4,1,7,0,10,2,8,9,3]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,false,true,false,false,false,false]] 8 [72,72,66,65,64,64,64,64] [1,1,1,1,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N128

namespace EFLM36Bulk.D000N129
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T151.g1224,[11,12,6,4,5,2,3,10,8,9,0,1,7]⟩,⟨EFLM36Tree.T160.g1289,[11,12,5,3,4,7,2,10,1,9,0,6,8]⟩,⟨EFLM36Tree.T152.g1230,[11,12,6,2,3,4,5,9,10,0,7,8,1]⟩,⟨EFLM36Tree.T160.g1293,[11,12,5,3,4,1,7,10,0,6,8,9,2]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,true,false,false,false,false,false]] 8 [72,72,67,64,64,64,64,64] [1,1,0,2,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N129

namespace EFLM36Bulk.D000N130
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T161.g1302,[11,12,5,4,1,7,6,10,0,3,8,9,2]⟩,⟨EFLM36Tree.T159.g1286,[11,12,5,3,1,7,4,9,10,2,0,6,8]⟩,⟨EFLM36Tree.T159.g1281,[11,12,5,4,1,7,6,10,0,2,8,9,3]⟩,⟨EFLM36Tree.T160.g1294,[11,12,5,3,1,7,4,10,0,6,8,9,2]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [73,72,66,64,64,64,64,64] [0,1,1,2,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N130
