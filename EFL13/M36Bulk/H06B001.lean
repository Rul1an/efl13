module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T147
public import EFL13.M36Tree.T150
public import EFL13.M36Tree.T151
public import EFL13.M36Tree.T156
public import EFL13.M36Tree.T157
public import EFL13.M36Tree.T158
public import EFL13.M36Tree.T161
public import EFL13.M36Tree.T162
@[expose] public section

namespace EFLM36Bulk.D000N074
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T150.g1210,[12,11,6,7,1,5,2,3,4,0,8,10,9]⟩,⟨EFLM36Tree.T150.g1210,[12,11,6,7,5,1,2,3,4,0,10,8,9]⟩,⟨EFLM36Tree.T150.g1210,[12,11,6,5,7,1,2,3,4,10,0,8,9]⟩,⟨EFLM36Tree.T150.g1210,[12,11,6,7,1,5,2,4,3,0,8,10,9]⟩,⟨EFLM36Tree.T150.g1211,[11,12,6,1,2,4,7,5,3,8,9,10,0]⟩,⟨EFLM36Tree.T150.g1211,[11,12,6,2,1,4,7,5,3,9,8,10,0]⟩,⟨EFLM36Tree.T150.g1210,[12,11,6,7,5,1,2,4,3,0,10,8,9]⟩,⟨EFLM36Tree.T150.g1211,[11,12,6,1,2,4,7,3,5,8,9,10,0]⟩,⟨EFLM36Tree.T150.g1211,[11,12,6,2,4,1,7,5,3,9,10,8,0]⟩,⟨EFLM36Tree.T150.g1210,[12,11,6,5,7,1,2,4,3,10,0,8,9]⟩,⟨EFLM36Tree.T150.g1211,[11,12,6,2,1,4,7,3,5,9,8,10,0]⟩,⟨EFLM36Tree.T150.g1211,[11,12,6,2,4,1,7,3,5,9,10,8,0]⟩,⟨EFLM36Tree.T156.g1264,[11,12,5,4,6,3,7,2,8,10,0,9,1]⟩,⟨EFLM36Tree.T156.g1264,[11,12,5,6,4,3,7,2,8,0,10,9,1]⟩,⟨EFLM36Tree.T156.g1264,[11,12,5,6,3,4,7,2,8,0,9,10,1]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[false,false,false,false,false,true]] 6 [288,288,264,260,258,257] [1,1,1,1,1,1] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N074

namespace EFLM36Bulk.D000N075
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T150.g1210,[12,11,6,7,1,5,4,2,3,0,8,10,9]⟩,⟨EFLM36Tree.T150.g1211,[11,12,6,1,2,4,5,7,3,8,9,10,0]⟩,⟨EFLM36Tree.T150.g1211,[11,12,6,2,1,4,5,7,3,9,8,10,0]⟩,⟨EFLM36Tree.T150.g1211,[11,12,6,1,2,4,5,3,7,8,9,10,0]⟩,⟨EFLM36Tree.T150.g1211,[11,12,6,2,1,4,5,3,7,9,8,10,0]⟩,⟨EFLM36Tree.T147.g1191,[11,12,6,2,3,4,5,0,7,8,9,10,1]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[false,false,false,false,true,false]] 6 [288,288,264,260,259,256] [1,1,1,1,0,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N075

namespace EFLM36Bulk.D000N076
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T150.g1210,[12,11,6,7,5,1,4,2,3,0,10,8,9]⟩,⟨EFLM36Tree.T150.g1211,[11,12,6,1,2,4,3,7,5,8,9,10,0]⟩,⟨EFLM36Tree.T150.g1211,[11,12,6,2,4,1,5,7,3,9,10,8,0]⟩,⟨EFLM36Tree.T150.g1211,[11,12,6,1,2,4,3,5,7,8,9,10,0]⟩,⟨EFLM36Tree.T150.g1211,[11,12,6,2,4,1,5,3,7,9,10,8,0]⟩,⟨EFLM36Tree.T147.g1191,[11,12,6,2,4,3,5,0,7,8,10,9,1]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[false,false,false,true,false,false]] 6 [288,288,264,261,258,256] [1,1,1,0,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N076

namespace EFLM36Bulk.D000N077
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T150.g1210,[12,11,6,5,7,1,4,2,3,10,0,8,9]⟩,⟨EFLM36Tree.T150.g1211,[11,12,6,2,1,4,3,7,5,9,8,10,0]⟩,⟨EFLM36Tree.T150.g1211,[11,12,6,2,4,1,3,7,5,9,10,8,0]⟩,⟨EFLM36Tree.T150.g1211,[11,12,6,2,1,4,3,5,7,9,8,10,0]⟩,⟨EFLM36Tree.T150.g1211,[11,12,6,2,4,1,3,5,7,9,10,8,0]⟩,⟨EFLM36Tree.T147.g1191,[11,12,6,4,2,3,5,0,7,10,8,9,1]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[false,false,true,false,false,false]] 6 [288,288,265,260,258,256] [1,1,0,1,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N077

namespace EFLM36Bulk.D000N078
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T156.g1264,[11,12,5,4,6,3,2,8,7,10,0,9,1]⟩,⟨EFLM36Tree.T156.g1264,[11,12,5,6,4,3,2,8,7,0,10,9,1]⟩,⟨EFLM36Tree.T156.g1264,[11,12,5,6,3,4,2,8,7,0,9,10,1]⟩,⟨EFLM36Tree.T147.g1191,[11,12,6,2,3,4,0,7,5,8,9,10,1]⟩,⟨EFLM36Tree.T147.g1191,[11,12,6,2,4,3,0,7,5,8,10,9,1]⟩,⟨EFLM36Tree.T147.g1191,[11,12,6,4,2,3,0,7,5,10,8,9,1]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[true,false,false,false,false,false]] 6 [289,288,264,260,258,256] [0,1,1,1,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N078

namespace EFLM36Bulk.D000N101
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T161.g1304,[12,11,6,7,3,2,4,5,0,1,9,8,10]⟩,⟨EFLM36Tree.T161.g1304,[12,11,7,6,3,2,4,5,1,0,9,8,10]⟩,⟨EFLM36Tree.T161.g1304,[12,11,7,3,6,2,4,5,1,9,0,8,10]⟩,⟨EFLM36Tree.T161.g1304,[12,11,6,7,3,4,2,5,0,1,9,10,8]⟩,⟨EFLM36Tree.T161.g1304,[12,11,7,6,3,4,2,5,1,0,9,10,8]⟩,⟨EFLM36Tree.T161.g1304,[12,11,7,3,6,4,2,5,1,9,0,10,8]⟩,⟨EFLM36Tree.T162.g1305,[11,12,2,3,4,7,6,5,8,9,10,1,0]⟩,⟨EFLM36Tree.T162.g1305,[11,12,2,3,4,6,7,5,8,9,10,0,1]⟩,⟨EFLM36Tree.T161.g1303,[11,12,2,6,4,7,3,5,8,0,10,1,9]⟩,⟨EFLM36Tree.T162.g1305,[11,12,2,4,3,7,6,5,8,10,9,1,0]⟩,⟨EFLM36Tree.T162.g1305,[11,12,2,4,3,6,7,5,8,10,9,0,1]⟩,⟨EFLM36Tree.T161.g1303,[11,12,2,4,6,7,3,5,8,10,0,1,9]⟩,⟨EFLM36Tree.T162.g1305,[11,12,4,2,3,7,6,5,10,8,9,1,0]⟩,⟨EFLM36Tree.T162.g1305,[11,12,4,2,3,6,7,5,10,8,9,0,1]⟩,⟨EFLM36Tree.T161.g1303,[11,12,4,2,6,7,3,5,10,8,0,1,9]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[false,false,false,false,false,true]] 6 [288,272,264,260,258,257] [1,1,1,1,1,1] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N101

namespace EFLM36Bulk.D000N102
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T161.g1304,[12,11,6,7,3,4,5,2,0,1,9,10,8]⟩,⟨EFLM36Tree.T161.g1304,[12,11,7,6,3,4,5,2,1,0,9,10,8]⟩,⟨EFLM36Tree.T161.g1304,[12,11,7,3,6,4,5,2,1,9,0,10,8]⟩,⟨EFLM36Tree.T151.g1219,[12,11,1,2,6,3,4,5,7,8,10,9,0]⟩,⟨EFLM36Tree.T151.g1219,[12,11,1,6,2,3,4,5,7,10,8,9,0]⟩,⟨EFLM36Tree.T151.g1219,[12,11,6,1,2,3,4,5,10,7,8,9,0]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[false,false,false,false,true,false]] 6 [288,272,264,260,259,256] [1,1,1,1,0,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N102

namespace EFLM36Bulk.D000N103
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T162.g1305,[11,12,2,3,4,7,5,6,8,9,10,1,0]⟩,⟨EFLM36Tree.T162.g1305,[11,12,2,3,4,6,5,7,8,9,10,0,1]⟩,⟨EFLM36Tree.T161.g1303,[11,12,2,6,4,7,5,3,8,0,10,1,9]⟩,⟨EFLM36Tree.T151.g1219,[12,11,1,2,6,3,5,4,7,8,10,9,0]⟩,⟨EFLM36Tree.T151.g1220,[11,12,1,3,5,2,6,4,7,9,10,8,0]⟩,⟨EFLM36Tree.T151.g1220,[11,12,3,1,5,2,6,4,9,7,10,8,0]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[false,false,false,true,false,false]] 6 [288,272,264,261,258,256] [1,1,1,0,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N103

namespace EFLM36Bulk.D000N104
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T162.g1305,[11,12,2,4,3,7,5,6,8,10,9,1,0]⟩,⟨EFLM36Tree.T162.g1305,[11,12,2,4,3,6,5,7,8,10,9,0,1]⟩,⟨EFLM36Tree.T161.g1303,[11,12,2,4,6,7,5,3,8,10,0,1,9]⟩,⟨EFLM36Tree.T151.g1219,[12,11,1,6,2,3,5,4,7,10,8,9,0]⟩,⟨EFLM36Tree.T151.g1220,[11,12,1,3,5,2,4,6,7,9,10,8,0]⟩,⟨EFLM36Tree.T151.g1220,[11,12,3,5,1,2,6,4,9,10,7,8,0]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[false,false,true,false,false,false]] 6 [288,272,265,260,258,256] [1,1,0,1,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N104

namespace EFLM36Bulk.D000N105
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T162.g1305,[11,12,4,2,3,7,5,6,10,8,9,1,0]⟩,⟨EFLM36Tree.T162.g1305,[11,12,4,2,3,6,5,7,10,8,9,0,1]⟩,⟨EFLM36Tree.T161.g1303,[11,12,4,2,6,7,5,3,10,8,0,1,9]⟩,⟨EFLM36Tree.T151.g1219,[12,11,6,1,2,3,5,4,10,7,8,9,0]⟩,⟨EFLM36Tree.T151.g1220,[11,12,3,1,5,2,4,6,9,7,10,8,0]⟩,⟨EFLM36Tree.T151.g1220,[11,12,3,5,1,2,4,6,9,10,7,8,0]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[false,true,false,false,false,false]] 6 [288,273,264,260,258,256] [1,0,1,1,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N105

namespace EFLM36Bulk.D000N106
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T158.g1273,[12,11,3,4,6,5,1,7,8,9,0,10,2]⟩,⟨EFLM36Tree.T158.g1273,[12,11,3,6,4,5,1,7,8,0,9,10,2]⟩,⟨EFLM36Tree.T158.g1274,[12,11,4,6,5,3,1,7,9,0,10,8,2]⟩,⟨EFLM36Tree.T158.g1273,[12,11,6,3,4,5,1,7,0,8,9,10,2]⟩,⟨EFLM36Tree.T158.g1274,[12,11,6,4,5,3,1,7,0,9,10,8,2]⟩,⟨EFLM36Tree.T158.g1274,[12,11,6,5,4,3,1,7,0,10,9,8,2]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[true,false,false,false,false,false]] 6 [289,272,264,260,258,256] [0,1,1,1,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N106

namespace EFLM36Bulk.D006N007
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T157.g1265,[12,3,4,5,8,7,6,9,10,11,2,1,0]⟩,⟨EFLM36Tree.T157.g1265,[12,3,4,5,7,8,6,9,10,11,1,2,0]⟩,⟨EFLM36Tree.T157.g1265,[12,3,4,7,5,8,6,9,10,1,11,2,0]⟩,⟨EFLM36Tree.T157.g1265,[12,3,4,5,8,6,7,9,10,11,2,0,1]⟩,⟨EFLM36Tree.T157.g1265,[12,3,4,5,7,6,8,9,10,11,1,0,2]⟩,⟨EFLM36Tree.T157.g1265,[12,3,4,7,5,6,8,9,10,1,11,0,2]⟩,⟨EFLM36Tree.T157.g1265,[12,3,4,5,6,8,7,9,10,11,0,2,1]⟩,⟨EFLM36Tree.T157.g1265,[12,3,4,5,6,7,8,9,10,11,0,1,2]⟩,⟨EFLM36Tree.T157.g1265,[12,3,4,7,6,5,8,9,10,1,0,11,2]⟩,⟨EFLM36Tree.T157.g1265,[12,3,4,6,5,8,7,9,10,0,11,2,1]⟩,⟨EFLM36Tree.T157.g1265,[12,3,4,6,5,7,8,9,10,0,11,1,2]⟩,⟨EFLM36Tree.T157.g1265,[12,3,4,6,7,5,8,9,10,0,1,11,2]⟩,⟨EFLM36Tree.T157.g1265,[12,3,6,4,5,8,7,9,0,10,11,2,1]⟩,⟨EFLM36Tree.T157.g1265,[12,3,6,4,5,7,8,9,0,10,11,1,2]⟩,⟨EFLM36Tree.T157.g1265,[12,3,6,4,7,5,8,9,0,10,1,11,2]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[false,false,false,false,false,true]] 6 [288,272,264,260,258,257] [1,1,1,1,1,1] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N007
