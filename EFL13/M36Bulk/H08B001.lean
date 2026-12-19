module
public import EFL13.M36Bulk.H07B001
public import EFL13.M36Bulk.H07B002
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T147
public import EFL13.M36Tree.T148
public import EFL13.M36Tree.T150
public import EFL13.M36Tree.T153
public import EFL13.M36Tree.T154
public import EFL13.M36Tree.T155
public import EFL13.M36Tree.T156
public import EFL13.M36Tree.T157
public import EFL13.M36Tree.T162
@[expose] public section

namespace EFLM36Bulk.D000N037
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false]] 8 [80,72,72,72,72,68,64,64] [1,1,1,1,1,1,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false],[false,false,false,false,true,false,false],[true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N038.done,EFLM36Bulk.D000N043.done,EFLM36Bulk.D000N044.done,True.intro⟩
end EFLM36Bulk.D000N037

namespace EFLM36Bulk.D000N047
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,true,false]] 8 [80,76,72,72,72,66,65,64] [1,0,1,1,1,1,1,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true],[false,false,false,false,false,true,false],[false,false,false,false,true,false,false],[false,true,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N048.done,EFLM36Bulk.D000N049.done,EFLM36Bulk.D000N050.done,EFLM36Bulk.D000N051.done,True.intro⟩
end EFLM36Bulk.D000N047

namespace EFLM36Bulk.D000N052
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1188,[11,12,0,1,2,3,7,5,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1188,[11,12,0,1,2,3,7,5,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,8,4,5,6,2,3,1,7,10,0,9]⟩,⟨EFLM36Tree.T147.g1188,[11,12,0,1,2,3,7,4,5,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,8,4,5,6,2,1,7,3,10,0,9]⟩,⟨EFLM36Tree.T155.g1253,[11,12,1,4,5,2,7,8,6,3,10,0,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false,false]] 8 [80,76,72,72,72,67,64,64] [1,0,1,1,1,0,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N052

namespace EFLM36Bulk.D000N053
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T155.g1253,[12,11,7,6,8,3,1,2,4,5,0,9,10]⟩,⟨EFLM36Tree.T155.g1255,[11,12,1,3,2,4,7,8,6,5,9,10,0]⟩,⟨EFLM36Tree.T155.g1255,[11,12,1,4,2,3,7,8,6,5,10,9,0]⟩,⟨EFLM36Tree.T155.g1255,[11,12,1,3,2,4,7,8,5,6,9,10,0]⟩,⟨EFLM36Tree.T155.g1255,[11,12,1,4,2,3,7,8,5,6,10,9,0]⟩,⟨EFLM36Tree.T153.g1236,[12,11,7,4,8,5,1,2,0,6,9,10,3]⟩,⟨EFLM36Tree.T155.g1253,[11,12,1,4,2,5,7,8,6,3,10,0,9]⟩,⟨EFLM36Tree.T153.g1237,[11,12,0,4,1,2,6,7,8,5,9,10,3]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false,false]] 8 [80,76,73,72,72,66,64,64] [1,0,0,1,1,1,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N053

namespace EFLM36Bulk.D000N054
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T155.g1254,[11,12,2,3,1,7,8,6,4,5,9,0,10]⟩,⟨EFLM36Tree.T155.g1254,[11,12,2,3,1,7,8,4,6,5,9,10,0]⟩,⟨EFLM36Tree.T155.g1252,[11,12,2,4,1,7,8,6,3,5,10,0,9]⟩,⟨EFLM36Tree.T155.g1254,[11,12,2,3,1,7,8,4,5,6,9,10,0]⟩,⟨EFLM36Tree.T155.g1252,[11,12,2,4,1,7,8,6,5,3,10,0,9]⟩,⟨EFLM36Tree.T153.g1235,[11,12,1,4,0,6,7,5,2,8,9,10,3]⟩,⟨EFLM36Tree.T155.g1252,[11,12,2,4,1,7,8,5,6,3,10,0,9]⟩,⟨EFLM36Tree.T153.g1235,[11,12,1,4,0,6,7,2,8,5,9,10,3]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false]] 8 [81,76,72,72,72,66,64,64] [0,0,1,1,1,1,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N054

namespace EFLM36Bulk.D000N059
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false]] 8 [80,72,72,72,72,65,64,64] [1,1,1,1,1,1,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false],[false,false,false,false,true,false,false],[true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N060.done,EFLM36Bulk.D000N065.done,EFLM36Bulk.D000N066.done,True.intro⟩
end EFLM36Bulk.D000N059

namespace EFLM36Bulk.D000N067
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T155.g1254,[11,12,1,7,2,3,8,6,4,5,9,0,10]⟩,⟨EFLM36Tree.T155.g1254,[11,12,1,7,2,3,8,4,6,5,9,10,0]⟩,⟨EFLM36Tree.T155.g1252,[11,12,1,7,2,4,8,6,3,5,10,0,9]⟩,⟨EFLM36Tree.T155.g1254,[11,12,1,7,2,3,8,4,5,6,9,10,0]⟩,⟨EFLM36Tree.T155.g1252,[11,12,1,7,2,4,8,6,5,3,10,0,9]⟩,⟨EFLM36Tree.T153.g1235,[11,12,0,6,1,4,7,5,2,8,9,10,3]⟩,⟨EFLM36Tree.T155.g1252,[11,12,1,7,2,4,8,5,6,3,10,0,9]⟩,⟨EFLM36Tree.T153.g1235,[11,12,0,6,1,4,7,2,8,5,9,10,3]⟩,⟨EFLM36Tree.T153.g1236,[11,12,0,6,1,2,7,8,4,5,9,10,3]⟩,⟨EFLM36Tree.T162.g1310,[11,12,1,6,2,3,7,8,4,9,0,5,10]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,true,false,false,false,false,false,false]] 8 [80,73,72,72,72,64,64,64] [1,0,1,1,1,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N067

namespace EFLM36Bulk.D000N068
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T155.g1251,[11,12,1,7,2,8,6,3,4,5,0,9,10]⟩,⟨EFLM36Tree.T155.g1251,[11,12,1,7,2,8,6,4,3,5,0,10,9]⟩,⟨EFLM36Tree.T155.g1251,[11,12,1,7,2,8,4,6,3,5,10,0,9]⟩,⟨EFLM36Tree.T155.g1251,[11,12,1,7,2,8,6,4,5,3,0,10,9]⟩,⟨EFLM36Tree.T155.g1251,[11,12,1,7,2,8,4,6,5,3,10,0,9]⟩,⟨EFLM36Tree.T153.g1234,[11,12,0,6,1,7,4,5,2,8,9,10,3]⟩,⟨EFLM36Tree.T155.g1251,[11,12,1,7,2,8,4,5,6,3,10,0,9]⟩,⟨EFLM36Tree.T153.g1234,[11,12,0,6,1,7,4,2,8,5,9,10,3]⟩,⟨EFLM36Tree.T153.g1234,[11,12,0,6,1,7,2,8,4,5,9,10,3]⟩,⟨EFLM36Tree.T162.g1309,[11,12,1,6,2,7,3,8,4,9,0,5,10]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,72,72,72,72,64,64,64] [0,1,1,1,1,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N068

namespace EFLM36Bulk.D000N072
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false]] 8 [80,72,72,72,66,65,64,64] [1,1,1,1,1,1,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false],[false,false,false,false,true,false,false],[false,false,false,true,false,false,false],[true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N073.done,EFLM36Bulk.D000N079.done,EFLM36Bulk.D000N080.done,EFLM36Bulk.D000N081.done,True.intro⟩
end EFLM36Bulk.D000N072

namespace EFLM36Bulk.D000N082
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T150.g1212,[11,12,6,2,3,1,7,4,5,9,8,0,10]⟩,⟨EFLM36Tree.T150.g1212,[11,12,6,2,3,1,4,7,5,9,8,10,0]⟩,⟨EFLM36Tree.T150.g1210,[11,12,6,2,3,4,7,1,5,9,10,0,8]⟩,⟨EFLM36Tree.T150.g1212,[11,12,6,2,3,1,4,5,7,9,8,10,0]⟩,⟨EFLM36Tree.T150.g1210,[11,12,6,2,3,4,7,5,1,9,10,0,8]⟩,⟨EFLM36Tree.T147.g1190,[11,12,6,4,5,2,3,0,7,10,8,9,1]⟩,⟨EFLM36Tree.T150.g1210,[11,12,6,2,3,4,5,7,1,9,10,0,8]⟩,⟨EFLM36Tree.T147.g1190,[11,12,6,4,5,2,0,7,3,10,8,9,1]⟩,⟨EFLM36Tree.T147.g1192,[11,12,6,4,5,0,7,2,3,10,8,9,1]⟩,⟨EFLM36Tree.T154.g1243,[11,12,5,3,4,1,7,2,8,10,0,6,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,true,false,false,false]] 8 [80,72,72,72,67,64,64,64] [1,1,1,1,0,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N082

namespace EFLM36Bulk.D000N083
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T157.g1267,[11,12,5,3,2,4,8,7,6,9,10,1,0]⟩,⟨EFLM36Tree.T157.g1267,[11,12,5,3,2,4,8,6,7,9,10,0,1]⟩,⟨EFLM36Tree.T157.g1266,[11,12,5,3,2,6,8,7,4,9,0,1,10]⟩,⟨EFLM36Tree.T147.g1192,[12,11,6,2,7,3,0,4,5,8,9,10,1]⟩,⟨EFLM36Tree.T148.g1193,[11,12,6,2,0,4,7,3,5,8,10,9,1]⟩,⟨EFLM36Tree.T148.g1193,[11,12,6,4,0,2,7,3,5,10,8,9,1]⟩,⟨EFLM36Tree.T148.g1193,[11,12,6,2,0,4,7,5,3,8,10,9,1]⟩,⟨EFLM36Tree.T148.g1193,[11,12,6,4,0,2,7,5,3,10,8,9,1]⟩,⟨EFLM36Tree.T156.g1261,[11,12,5,6,1,4,7,2,8,0,10,9,3]⟩,⟨EFLM36Tree.T147.g1192,[11,12,6,4,0,5,7,2,3,10,8,9,1]⟩,⟨EFLM36Tree.T154.g1243,[11,12,5,3,1,4,7,2,8,10,0,6,9]⟩,⟨EFLM36Tree.T156.g1262,[12,11,5,6,7,8,1,2,4,0,10,9,3]⟩,⟨EFLM36Tree.T154.g1244,[11,12,5,3,1,2,7,8,4,10,0,6,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,true,false,false,false,false,false,false]] 8 [80,73,72,72,66,64,64,64] [1,0,1,1,1,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N083

namespace EFLM36Bulk.D000N084
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T156.g1264,[12,11,5,7,2,8,6,3,4,1,0,9,10]⟩,⟨EFLM36Tree.T156.g1264,[12,11,5,7,2,8,6,4,3,1,0,10,9]⟩,⟨EFLM36Tree.T156.g1264,[12,11,5,7,2,8,4,6,3,1,10,0,9]⟩,⟨EFLM36Tree.T147.g1190,[12,11,6,3,0,7,2,4,5,9,8,10,1]⟩,⟨EFLM36Tree.T147.g1190,[12,11,6,3,0,7,4,2,5,9,10,8,1]⟩,⟨EFLM36Tree.T147.g1191,[12,11,6,5,0,7,2,3,4,10,8,9,1]⟩,⟨EFLM36Tree.T147.g1190,[12,11,6,3,0,7,4,5,2,9,10,8,1]⟩,⟨EFLM36Tree.T147.g1191,[12,11,6,5,0,7,2,4,3,10,8,9,1]⟩,⟨EFLM36Tree.T156.g1260,[12,11,5,6,2,8,4,1,7,0,10,9,3]⟩,⟨EFLM36Tree.T147.g1191,[12,11,6,5,0,7,4,2,3,10,8,9,1]⟩,⟨EFLM36Tree.T154.g1242,[11,12,5,3,1,7,4,2,8,10,0,6,9]⟩,⟨EFLM36Tree.T156.g1260,[12,11,5,6,2,8,1,7,4,0,10,9,3]⟩,⟨EFLM36Tree.T154.g1242,[11,12,5,3,1,7,2,8,4,10,0,6,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,72,72,72,66,64,64,64] [0,1,1,1,1,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N084
