module
public import EFL13.M36Bulk.H08B000
public import EFL13.M36Bulk.H08B001
public import EFL13.M36Bulk.H08B002
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T147
public import EFL13.M36Tree.T148
public import EFL13.M36Tree.T153
public import EFL13.M36Tree.T154
public import EFL13.M36Tree.T155
public import EFL13.M36Tree.T156
public import EFL13.M36Tree.T157
public import EFL13.M36Tree.T162
@[expose] public section

namespace EFLM36Bulk.D000N004
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false]] 9 [40,40,36,36,36,36,34,33,32] [1,1,1,1,1,1,1,1,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,true],[false,false,false,false,false,false,true,false],[false,false,false,false,false,true,false,false],[false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N005.done,EFLM36Bulk.D000N010.done,EFLM36Bulk.D000N011.done,EFLM36Bulk.D000N012.done,EFLM36Bulk.D000N017.done,True.intro⟩
end EFLM36Bulk.D000N004

namespace EFLM36Bulk.D000N023
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,true,false,false]] 9 [40,40,36,36,36,36,35,32,32] [1,1,1,1,1,1,0,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true,false],[false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N024.done,EFLM36Bulk.D000N025.done,EFLM36Bulk.D000N026.done,True.intro⟩
end EFLM36Bulk.D000N023

namespace EFLM36Bulk.D000N027
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false,false,false]] 9 [40,40,37,36,36,36,34,32,32] [1,1,0,1,1,1,1,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true,false],[false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N028.done,EFLM36Bulk.D000N033.done,EFLM36Bulk.D000N034.done,EFLM36Bulk.D000N035.done,True.intro⟩
end EFLM36Bulk.D000N027

namespace EFLM36Bulk.D000N036
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,36,36,36,36,34,32,32] [0,1,1,1,1,1,1,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N037.done,True.intro⟩
end EFLM36Bulk.D000N036

namespace EFLM36Bulk.D000N046
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false]] 9 [40,40,38,36,36,36,33,32,32] [1,1,0,1,1,1,1,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true,false],[false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N047.done,EFLM36Bulk.D000N052.done,EFLM36Bulk.D000N053.done,EFLM36Bulk.D000N054.done,True.intro⟩
end EFLM36Bulk.D000N046

namespace EFLM36Bulk.D000N055
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T155.g1253,[12,11,7,8,6,3,1,2,4,5,0,9,10]⟩,⟨EFLM36Tree.T155.g1255,[11,12,1,2,3,4,7,8,6,5,9,10,0]⟩,⟨EFLM36Tree.T155.g1255,[11,12,1,2,4,3,7,8,6,5,10,9,0]⟩,⟨EFLM36Tree.T155.g1255,[11,12,1,2,3,4,7,8,5,6,9,10,0]⟩,⟨EFLM36Tree.T155.g1255,[11,12,1,2,4,3,7,8,5,6,10,9,0]⟩,⟨EFLM36Tree.T153.g1236,[12,11,7,8,4,5,1,2,0,6,9,10,3]⟩,⟨EFLM36Tree.T155.g1253,[11,12,1,2,4,5,7,8,6,3,10,0,9]⟩,⟨EFLM36Tree.T153.g1237,[11,12,0,1,4,2,6,7,8,5,9,10,3]⟩,⟨EFLM36Tree.T153.g1237,[11,12,0,1,2,4,6,7,8,5,9,10,3]⟩,⟨EFLM36Tree.T162.g1311,[11,12,1,2,3,4,6,7,8,9,0,5,10]⟩,⟨EFLM36Tree.T153.g1236,[11,12,1,2,0,6,7,8,4,5,9,10,3]⟩,⟨EFLM36Tree.T162.g1310,[11,12,2,3,1,6,7,8,4,9,0,5,10]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false]] 9 [40,40,38,37,36,36,32,32,32] [1,1,0,0,1,1,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N055

namespace EFLM36Bulk.D000N056
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T155.g1254,[11,12,2,1,7,3,8,6,4,5,9,0,10]⟩,⟨EFLM36Tree.T155.g1254,[11,12,2,1,7,3,8,4,6,5,9,10,0]⟩,⟨EFLM36Tree.T155.g1252,[11,12,2,1,7,4,8,6,3,5,10,0,9]⟩,⟨EFLM36Tree.T155.g1254,[11,12,2,1,7,3,8,4,5,6,9,10,0]⟩,⟨EFLM36Tree.T155.g1252,[11,12,2,1,7,4,8,6,5,3,10,0,9]⟩,⟨EFLM36Tree.T153.g1235,[11,12,1,0,6,4,7,5,2,8,9,10,3]⟩,⟨EFLM36Tree.T155.g1252,[11,12,2,1,7,4,8,5,6,3,10,0,9]⟩,⟨EFLM36Tree.T153.g1235,[11,12,1,0,6,4,7,2,8,5,9,10,3]⟩,⟨EFLM36Tree.T153.g1236,[11,12,1,0,6,2,7,8,4,5,9,10,3]⟩,⟨EFLM36Tree.T162.g1310,[11,12,2,1,6,3,7,8,4,9,0,5,10]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,38,36,36,36,32,32,32] [0,1,0,1,1,1,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N056

namespace EFLM36Bulk.D000N058
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false]] 9 [40,40,36,36,36,36,32,32,32] [1,1,1,1,1,1,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N059.done,EFLM36Bulk.D000N067.done,EFLM36Bulk.D000N068.done,True.intro⟩
end EFLM36Bulk.D000N058

namespace EFLM36Bulk.D000N071
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false]] 9 [40,40,36,36,36,33,32,32,32] [1,1,1,1,1,1,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false,false],[false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N072.done,EFLM36Bulk.D000N082.done,EFLM36Bulk.D000N083.done,EFLM36Bulk.D000N084.done,True.intro⟩
end EFLM36Bulk.D000N071

namespace EFLM36Bulk.D000N085
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T157.g1267,[11,12,5,2,3,4,8,7,6,9,10,1,0]⟩,⟨EFLM36Tree.T157.g1267,[11,12,5,2,3,4,8,6,7,9,10,0,1]⟩,⟨EFLM36Tree.T157.g1266,[11,12,5,2,3,6,8,7,4,9,0,1,10]⟩,⟨EFLM36Tree.T147.g1192,[12,11,6,7,2,3,0,4,5,8,9,10,1]⟩,⟨EFLM36Tree.T148.g1193,[11,12,6,0,2,4,7,3,5,8,10,9,1]⟩,⟨EFLM36Tree.T148.g1193,[11,12,6,0,4,2,7,3,5,10,8,9,1]⟩,⟨EFLM36Tree.T148.g1193,[11,12,6,0,2,4,7,5,3,8,10,9,1]⟩,⟨EFLM36Tree.T148.g1193,[11,12,6,0,4,2,7,5,3,10,8,9,1]⟩,⟨EFLM36Tree.T156.g1261,[11,12,5,1,6,4,7,2,8,0,10,9,3]⟩,⟨EFLM36Tree.T147.g1192,[11,12,6,0,4,5,7,2,3,10,8,9,1]⟩,⟨EFLM36Tree.T154.g1243,[11,12,5,1,3,4,7,2,8,10,0,6,9]⟩,⟨EFLM36Tree.T156.g1262,[12,11,5,7,6,8,1,2,4,0,10,9,3]⟩,⟨EFLM36Tree.T154.g1244,[11,12,5,1,3,2,7,8,4,10,0,6,9]⟩,⟨EFLM36Tree.T156.g1262,[12,11,5,7,8,6,1,2,4,0,10,9,3]⟩,⟨EFLM36Tree.T154.g1244,[11,12,5,1,2,3,7,8,4,10,0,6,9]⟩,⟨EFLM36Tree.T153.g1240,[11,12,5,0,1,2,6,7,8,3,9,10,4]⟩,⟨EFLM36Tree.T156.g1261,[12,11,5,7,2,8,1,6,4,0,10,9,3]⟩,⟨EFLM36Tree.T154.g1243,[12,11,5,7,2,8,1,3,4,10,0,6,9]⟩,⟨EFLM36Tree.T153.g1239,[11,12,5,1,0,6,7,2,8,3,9,10,4]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,true,false,false,false,false,false,false]] 9 [40,40,37,36,36,32,32,32,32] [1,1,0,1,1,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N085

namespace EFLM36Bulk.D000N086
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T156.g1264,[12,11,5,2,8,7,6,3,4,1,0,9,10]⟩,⟨EFLM36Tree.T156.g1264,[12,11,5,2,8,7,6,4,3,1,0,10,9]⟩,⟨EFLM36Tree.T156.g1264,[12,11,5,2,8,7,4,6,3,1,10,0,9]⟩,⟨EFLM36Tree.T147.g1190,[12,11,6,0,7,3,2,4,5,9,8,10,1]⟩,⟨EFLM36Tree.T147.g1190,[12,11,6,0,7,3,4,2,5,9,10,8,1]⟩,⟨EFLM36Tree.T147.g1191,[12,11,6,0,7,5,2,3,4,10,8,9,1]⟩,⟨EFLM36Tree.T147.g1190,[12,11,6,0,7,3,4,5,2,9,10,8,1]⟩,⟨EFLM36Tree.T147.g1191,[12,11,6,0,7,5,2,4,3,10,8,9,1]⟩,⟨EFLM36Tree.T156.g1260,[12,11,5,2,8,6,4,1,7,0,10,9,3]⟩,⟨EFLM36Tree.T147.g1191,[12,11,6,0,7,5,4,2,3,10,8,9,1]⟩,⟨EFLM36Tree.T154.g1242,[11,12,5,1,7,3,4,2,8,10,0,6,9]⟩,⟨EFLM36Tree.T156.g1260,[12,11,5,2,8,6,1,7,4,0,10,9,3]⟩,⟨EFLM36Tree.T154.g1242,[11,12,5,1,7,3,2,8,4,10,0,6,9]⟩,⟨EFLM36Tree.T156.g1261,[12,11,5,2,8,7,1,6,4,0,10,9,3]⟩,⟨EFLM36Tree.T154.g1243,[12,11,5,2,8,7,1,3,4,10,0,6,9]⟩,⟨EFLM36Tree.T153.g1239,[11,12,5,0,6,1,7,2,8,3,9,10,4]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,36,36,36,32,32,32,32] [0,1,1,1,1,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N086

namespace EFLM36Bulk.D000N089
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,true,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false]] 9 [40,40,36,36,32,32,32,32,32] [1,1,1,1,2,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,false,false,false,false],[false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N090.done,EFLM36Bulk.D000N091.done,EFLM36Bulk.D000N092.done,True.intro⟩
end EFLM36Bulk.D000N089
