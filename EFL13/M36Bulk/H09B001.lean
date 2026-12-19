module
public import EFL13.M36Bulk.H08B002
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T121
public import EFL13.M36Tree.T123
public import EFL13.M36Tree.T151
public import EFL13.M36Tree.T157
public import EFL13.M36Tree.T158
public import EFL13.M36Tree.T159
public import EFL13.M36Tree.T160
public import EFL13.M36Tree.T161
public import EFL13.M36Tree.T162
public import EFL13.M36Tree.T163
@[expose] public section

namespace EFLM36Bulk.D000N098
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false]] 9 [40,36,36,36,34,33,32,32,32] [1,1,1,1,1,1,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N099.done,EFLM36Bulk.D000N111.done,EFLM36Bulk.D000N112.done,EFLM36Bulk.D000N113.done,True.intro⟩
end EFLM36Bulk.D000N098

namespace EFLM36Bulk.D000N114
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T161.g1304,[11,12,4,5,2,7,3,6,10,8,1,9,0]⟩,⟨EFLM36Tree.T161.g1304,[11,12,4,5,2,7,6,3,10,8,1,0,9]⟩,⟨EFLM36Tree.T161.g1304,[11,12,4,5,2,6,7,3,10,8,0,1,9]⟩,⟨EFLM36Tree.T151.g1221,[11,12,3,4,1,2,5,6,9,7,8,10,0]⟩,⟨EFLM36Tree.T151.g1221,[11,12,3,4,1,5,2,6,9,7,10,8,0]⟩,⟨EFLM36Tree.T151.g1219,[11,12,3,4,5,1,2,6,9,10,7,8,0]⟩,⟨EFLM36Tree.T151.g1221,[11,12,3,4,1,5,6,2,9,7,10,8,0]⟩,⟨EFLM36Tree.T151.g1219,[11,12,3,4,5,1,6,2,9,10,7,8,0]⟩,⟨EFLM36Tree.T161.g1298,[12,11,4,5,6,3,1,7,10,0,9,8,2]⟩,⟨EFLM36Tree.T151.g1219,[11,12,3,4,5,6,1,2,9,10,7,8,0]⟩,⟨EFLM36Tree.T159.g1282,[12,11,4,5,3,2,1,7,10,9,0,6,8]⟩,⟨EFLM36Tree.T161.g1298,[12,11,4,5,6,1,7,3,10,0,9,8,2]⟩,⟨EFLM36Tree.T159.g1282,[12,11,4,5,3,1,7,2,10,9,0,6,8]⟩,⟨EFLM36Tree.T161.g1297,[11,12,4,5,1,7,6,3,10,0,9,8,2]⟩,⟨EFLM36Tree.T159.g1284,[11,12,2,3,1,7,4,5,9,10,0,6,8]⟩,⟨EFLM36Tree.T158.g1278,[12,11,4,5,7,1,0,6,10,2,8,9,3]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,true,false,false,false,false]] 9 [40,36,36,36,35,32,32,32,32] [1,1,1,1,0,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N114

namespace EFLM36Bulk.D000N115
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T158.g1276,[11,12,3,1,4,7,6,5,8,9,0,10,2]⟩,⟨EFLM36Tree.T158.g1275,[11,12,3,1,5,7,4,6,8,10,9,0,2]⟩,⟨EFLM36Tree.T158.g1275,[11,12,3,1,5,7,6,4,8,10,0,9,2]⟩,⟨EFLM36Tree.T158.g1275,[11,12,5,1,3,7,4,6,10,8,9,0,2]⟩,⟨EFLM36Tree.T158.g1275,[11,12,5,1,3,7,6,4,10,8,0,9,2]⟩,⟨EFLM36Tree.T158.g1276,[12,11,6,7,5,1,3,4,0,10,8,9,2]⟩,⟨EFLM36Tree.T161.g1297,[12,11,6,7,3,1,4,5,0,9,10,8,2]⟩,⟨EFLM36Tree.T161.g1299,[11,12,3,1,4,7,6,5,9,10,0,2,8]⟩,⟨EFLM36Tree.T161.g1299,[11,12,4,1,3,7,6,5,10,9,0,2,8]⟩,⟨EFLM36Tree.T161.g1299,[11,12,3,1,4,7,5,6,9,10,0,2,8]⟩,⟨EFLM36Tree.T159.g1283,[11,12,2,1,4,7,5,3,9,10,0,6,8]⟩,⟨EFLM36Tree.T161.g1299,[11,12,4,1,3,7,5,6,10,9,0,2,8]⟩,⟨EFLM36Tree.T159.g1283,[11,12,2,1,4,7,3,5,9,10,0,6,8]⟩,⟨EFLM36Tree.T157.g1269,[12,11,4,7,5,1,0,6,9,10,2,3,8]⟩,⟨EFLM36Tree.T163.g1315,[12,11,6,8,4,3,2,7,1,10,0,5,9]⟩,⟨EFLM36Tree.T161.g1297,[11,12,4,1,5,7,6,3,10,0,9,8,2]⟩,⟨EFLM36Tree.T159.g1284,[11,12,2,1,3,7,4,5,9,10,0,6,8]⟩,⟨EFLM36Tree.T158.g1278,[12,11,4,7,5,1,0,6,10,2,8,9,3]⟩,⟨EFLM36Tree.T157.g1270,[11,12,4,0,1,6,7,5,9,10,2,3,8]⟩,⟨EFLM36Tree.T163.g1316,[11,12,4,2,3,7,8,6,10,1,0,5,9]⟩,⟨EFLM36Tree.T158.g1279,[11,12,4,0,1,6,7,5,10,2,8,9,3]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,true,false,false,false,false,false,false,false]] 9 [40,37,36,36,34,32,32,32,32] [1,0,1,1,1,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N115

namespace EFLM36Bulk.D000N116
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T158.g1274,[11,12,3,1,7,4,6,5,8,9,0,10,2]⟩,⟨EFLM36Tree.T158.g1274,[11,12,3,1,7,6,4,5,8,0,9,10,2]⟩,⟨EFLM36Tree.T158.g1274,[11,12,3,1,7,6,5,4,8,0,10,9,2]⟩,⟨EFLM36Tree.T158.g1273,[11,12,5,1,7,3,4,6,10,8,9,0,2]⟩,⟨EFLM36Tree.T158.g1273,[11,12,5,1,7,3,6,4,10,8,0,9,2]⟩,⟨EFLM36Tree.T158.g1273,[11,12,5,1,7,6,3,4,10,0,8,9,2]⟩,⟨EFLM36Tree.T161.g1298,[11,12,3,1,7,6,4,5,9,0,10,2,8]⟩,⟨EFLM36Tree.T161.g1298,[11,12,3,1,7,4,6,5,9,10,0,2,8]⟩,⟨EFLM36Tree.T160.g1296,[11,12,4,1,7,6,3,5,10,0,9,8,2]⟩,⟨EFLM36Tree.T161.g1298,[11,12,3,1,7,4,5,6,9,10,0,2,8]⟩,⟨EFLM36Tree.T159.g1282,[11,12,2,1,7,4,5,3,9,10,0,6,8]⟩,⟨EFLM36Tree.T160.g1296,[11,12,4,1,7,6,5,3,10,0,9,8,2]⟩,⟨EFLM36Tree.T159.g1282,[11,12,2,1,7,4,3,5,9,10,0,6,8]⟩,⟨EFLM36Tree.T157.g1268,[11,12,4,0,6,5,1,7,9,10,2,3,8]⟩,⟨EFLM36Tree.T163.g1314,[11,12,4,2,7,6,3,8,10,1,0,5,9]⟩,⟨EFLM36Tree.T160.g1296,[11,12,4,1,7,5,6,3,10,0,9,8,2]⟩,⟨EFLM36Tree.T159.g1282,[11,12,2,1,7,3,4,5,9,10,0,6,8]⟩,⟨EFLM36Tree.T158.g1277,[11,12,4,0,6,5,1,7,10,2,8,9,3]⟩,⟨EFLM36Tree.T157.g1268,[11,12,4,0,6,1,7,5,9,10,2,3,8]⟩,⟨EFLM36Tree.T163.g1314,[11,12,4,2,7,3,8,6,10,1,0,5,9]⟩,⟨EFLM36Tree.T158.g1277,[11,12,4,0,6,1,7,5,10,2,8,9,3]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,36,36,36,34,32,32,32,32] [0,1,1,1,1,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N116

namespace EFLM36Bulk.D000N118
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T158.g1276,[11,12,1,3,4,7,6,5,8,9,0,10,2]⟩,⟨EFLM36Tree.T158.g1275,[11,12,1,3,5,7,4,6,8,10,9,0,2]⟩,⟨EFLM36Tree.T158.g1275,[11,12,1,3,5,7,6,4,8,10,0,9,2]⟩,⟨EFLM36Tree.T158.g1275,[11,12,1,5,3,7,4,6,10,8,9,0,2]⟩,⟨EFLM36Tree.T158.g1275,[11,12,1,5,3,7,6,4,10,8,0,9,2]⟩,⟨EFLM36Tree.T158.g1276,[12,11,7,6,5,1,3,4,0,10,8,9,2]⟩,⟨EFLM36Tree.T161.g1297,[12,11,7,6,3,1,4,5,0,9,10,8,2]⟩,⟨EFLM36Tree.T161.g1299,[11,12,1,3,4,7,6,5,9,10,0,2,8]⟩,⟨EFLM36Tree.T161.g1299,[11,12,1,4,3,7,6,5,10,9,0,2,8]⟩,⟨EFLM36Tree.T161.g1299,[11,12,1,3,4,7,5,6,9,10,0,2,8]⟩,⟨EFLM36Tree.T159.g1283,[11,12,1,2,4,7,5,3,9,10,0,6,8]⟩,⟨EFLM36Tree.T161.g1299,[11,12,1,4,3,7,5,6,10,9,0,2,8]⟩,⟨EFLM36Tree.T159.g1283,[11,12,1,2,4,7,3,5,9,10,0,6,8]⟩,⟨EFLM36Tree.T157.g1269,[12,11,7,4,5,1,0,6,9,10,2,3,8]⟩,⟨EFLM36Tree.T163.g1315,[12,11,8,6,4,3,2,7,1,10,0,5,9]⟩,⟨EFLM36Tree.T161.g1297,[11,12,1,4,5,7,6,3,10,0,9,8,2]⟩,⟨EFLM36Tree.T159.g1284,[11,12,1,2,3,7,4,5,9,10,0,6,8]⟩,⟨EFLM36Tree.T158.g1278,[12,11,7,4,5,1,0,6,10,2,8,9,3]⟩,⟨EFLM36Tree.T157.g1270,[11,12,0,4,1,6,7,5,9,10,2,3,8]⟩,⟨EFLM36Tree.T163.g1316,[11,12,2,4,3,7,8,6,10,1,0,5,9]⟩,⟨EFLM36Tree.T158.g1279,[11,12,0,4,1,6,7,5,10,2,8,9,3]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false]] 9 [40,38,36,36,33,32,32,32,32] [1,0,1,1,1,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N118

namespace EFLM36Bulk.D000N119
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T157.g1270,[11,12,0,1,4,6,7,5,9,10,2,3,8]⟩,⟨EFLM36Tree.T163.g1316,[11,12,2,3,4,7,8,6,10,1,0,5,9]⟩,⟨EFLM36Tree.T158.g1279,[11,12,0,1,4,6,7,5,10,2,8,9,3]⟩,⟨EFLM36Tree.T163.g1318,[11,12,1,2,3,6,7,8,0,5,9,10,4]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false,false],[false,false,true,false,false,false,false,false,false]] 9 [40,38,37,36,32,32,32,32,32] [1,0,0,1,2,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N119

namespace EFLM36Bulk.D000N120
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T157.g1269,[11,12,1,0,6,7,4,5,9,10,2,3,8]⟩,⟨EFLM36Tree.T163.g1315,[11,12,3,2,7,8,6,4,1,10,0,5,9]⟩,⟨EFLM36Tree.T158.g1278,[11,12,1,0,6,7,4,5,10,2,8,9,3]⟩,⟨EFLM36Tree.T163.g1317,[11,12,2,1,6,7,3,8,0,5,9,10,4]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,38,36,36,32,32,32,32,32] [0,0,1,1,2,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N120

namespace EFLM36Bulk.D000N122
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false]] 9 [40,36,36,36,32,32,32,32,32] [1,1,1,1,2,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N123.done,EFLM36Bulk.D000N124.done,True.intro⟩
end EFLM36Bulk.D000N122

namespace EFLM36Bulk.D000N127
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false]] 9 [40,36,36,33,32,32,32,32,32] [1,1,1,1,2,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,false,false,false,false],[false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N128.done,EFLM36Bulk.D000N129.done,EFLM36Bulk.D000N130.done,True.intro⟩
end EFLM36Bulk.D000N127

namespace EFLM36Bulk.D000N131
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T161.g1302,[11,12,5,1,4,7,6,10,0,3,8,9,2]⟩,⟨EFLM36Tree.T159.g1286,[11,12,5,1,3,7,4,9,10,2,0,6,8]⟩,⟨EFLM36Tree.T159.g1281,[11,12,5,1,4,7,6,10,0,2,8,9,3]⟩,⟨EFLM36Tree.T160.g1294,[11,12,5,1,3,7,4,10,0,6,8,9,2]⟩,⟨EFLM36Tree.T157.g1272,[11,12,5,0,1,6,7,2,8,9,3,4,10]⟩,⟨EFLM36Tree.T163.g1313,[11,12,4,2,3,7,8,0,5,9,1,6,10]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,true,false,false,false,false,false,false,false]] 9 [40,37,36,32,32,32,32,32,32] [1,0,1,2,2,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N131

namespace EFLM36Bulk.D000N132
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T161.g1301,[12,11,5,1,7,4,6,10,0,3,8,9,2]⟩,⟨EFLM36Tree.T159.g1285,[12,11,5,1,7,3,4,9,10,2,0,6,8]⟩,⟨EFLM36Tree.T158.g1280,[12,11,5,1,7,6,4,0,10,2,8,9,3]⟩,⟨EFLM36Tree.T160.g1293,[12,11,5,1,7,3,4,10,0,6,8,9,2]⟩,⟨EFLM36Tree.T157.g1271,[11,12,5,0,6,1,7,2,8,9,3,4,10]⟩,⟨EFLM36Tree.T162.g1312,[11,12,4,2,7,3,8,0,5,9,1,6,10]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,36,36,32,32,32,32,32,32] [0,1,1,2,2,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N132

namespace EFLM36Bulk.D001N029
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T123.g1000,[10,9,11,2,3,1,6,4,5,0,7,8,12]⟩,⟨EFLM36Tree.T123.g1000,[10,9,11,2,3,6,1,4,5,0,7,8,12]⟩,⟨EFLM36Tree.T123.g999,[10,9,11,2,3,1,7,4,5,0,6,8,12]⟩,⟨EFLM36Tree.T123.g1000,[10,9,11,2,1,3,6,4,5,0,7,8,12]⟩,⟨EFLM36Tree.T123.g1000,[10,9,11,2,1,6,3,4,5,0,7,8,12]⟩,⟨EFLM36Tree.T121.g984,[10,9,11,3,1,0,6,4,5,2,7,8,12]⟩,⟨EFLM36Tree.T123.g1000,[10,9,11,2,6,3,1,4,5,0,7,8,12]⟩,⟨EFLM36Tree.T123.g1000,[10,9,11,2,6,1,3,4,5,0,7,8,12]⟩,⟨EFLM36Tree.T121.g984,[10,11,9,3,1,0,6,4,5,7,2,8,12]⟩,⟨EFLM36Tree.T123.g999,[10,9,11,2,1,7,3,4,5,0,6,8,12]⟩,⟨EFLM36Tree.T121.g984,[10,9,11,3,0,6,1,4,5,2,7,8,12]⟩,⟨EFLM36Tree.T121.g984,[10,11,9,3,0,6,1,4,5,7,2,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,true,true,false,true,false,false],[false,false,false,false,false,false,false,true,false]] 9 [40,40,40,38,38,36,34,33,0] [1,1,1,0,0,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N029
