module
public import EFL13.M36Bulk.H06B000
public import EFL13.M36Bulk.H06B001
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T147
public import EFL13.M36Tree.T153
public import EFL13.M36Tree.T155
@[expose] public section

namespace EFLM36Bulk.D000N032
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T155.g1253,[12,11,6,7,3,8,1,2,4,5,0,9,10]⟩,⟨EFLM36Tree.T155.g1255,[11,12,3,1,4,2,7,8,6,5,9,10,0]⟩,⟨EFLM36Tree.T155.g1255,[11,12,4,1,3,2,7,8,6,5,10,9,0]⟩,⟨EFLM36Tree.T155.g1255,[11,12,3,1,4,2,7,8,5,6,9,10,0]⟩,⟨EFLM36Tree.T155.g1255,[11,12,4,1,3,2,7,8,5,6,10,9,0]⟩,⟨EFLM36Tree.T153.g1236,[12,11,4,7,5,8,1,2,0,6,9,10,3]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false],[false,true,false,false,false,false,false]] 7 [148,145,144,144,136,130,128] [0,0,1,1,1,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N032

namespace EFLM36Bulk.D000N038
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false]] 7 [144,144,144,144,136,129,128] [1,1,1,1,1,1,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true],[false,false,false,false,true,false],[false,false,false,true,false,false],[true,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N039.done,EFLM36Bulk.D000N040.done,EFLM36Bulk.D000N041.done,EFLM36Bulk.D000N042.done,True.intro⟩
end EFLM36Bulk.D000N038

namespace EFLM36Bulk.D000N043
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1187,[11,12,1,0,7,2,3,5,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1187,[11,12,1,0,7,2,3,5,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1249,[11,12,4,1,7,5,6,3,2,8,10,0,9]⟩,⟨EFLM36Tree.T147.g1187,[11,12,1,0,7,2,3,4,5,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1249,[11,12,4,1,7,5,6,2,8,3,10,0,9]⟩,⟨EFLM36Tree.T155.g1249,[11,12,4,1,7,5,2,8,6,3,10,0,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false],[false,false,false,false,true,false,false]] 7 [144,144,144,144,137,128,128] [1,1,1,1,0,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N043

namespace EFLM36Bulk.D000N044
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T155.g1254,[11,12,3,1,7,2,8,6,4,5,9,0,10]⟩,⟨EFLM36Tree.T155.g1254,[11,12,3,1,7,2,8,4,6,5,9,10,0]⟩,⟨EFLM36Tree.T155.g1252,[11,12,4,1,7,2,8,6,3,5,10,0,9]⟩,⟨EFLM36Tree.T155.g1254,[11,12,3,1,7,2,8,4,5,6,9,10,0]⟩,⟨EFLM36Tree.T155.g1252,[11,12,4,1,7,2,8,6,5,3,10,0,9]⟩,⟨EFLM36Tree.T153.g1235,[11,12,4,0,6,1,7,5,2,8,9,10,3]⟩,⟨EFLM36Tree.T155.g1252,[11,12,4,1,7,2,8,5,6,3,10,0,9]⟩,⟨EFLM36Tree.T153.g1235,[11,12,4,0,6,1,7,2,8,5,9,10,3]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false]] 7 [145,144,144,144,136,128,128] [0,1,1,1,1,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N044

namespace EFLM36Bulk.D000N048
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1186,[11,12,0,1,3,5,7,6,4,2,8,9,10]⟩,⟨EFLM36Tree.T147.g1186,[11,12,0,1,3,5,7,6,2,4,8,9,10]⟩,⟨EFLM36Tree.T155.g1252,[12,11,8,6,3,5,2,4,1,7,0,9,10]⟩,⟨EFLM36Tree.T147.g1186,[11,12,0,1,3,5,7,4,6,2,8,9,10]⟩,⟨EFLM36Tree.T147.g1186,[11,12,0,1,3,5,7,4,2,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1252,[12,11,8,6,5,3,2,4,1,7,0,10,9]⟩,⟨EFLM36Tree.T147.g1186,[11,12,0,1,3,5,7,2,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1186,[11,12,0,1,3,5,7,2,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1252,[12,11,8,5,6,3,2,4,1,7,10,0,9]⟩,⟨EFLM36Tree.T155.g1252,[12,11,8,6,3,5,2,1,7,4,0,9,10]⟩,⟨EFLM36Tree.T155.g1252,[12,11,8,6,5,3,2,1,7,4,0,10,9]⟩,⟨EFLM36Tree.T155.g1252,[12,11,8,5,6,3,2,1,7,4,10,0,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,true,false],[false,false,false,false,false,false,true]] 7 [152,144,144,144,132,130,129] [0,1,1,1,1,1,1] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N048

namespace EFLM36Bulk.D000N049
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1188,[11,12,0,3,1,2,7,5,6,4,9,8,10]⟩,⟨EFLM36Tree.T147.g1188,[11,12,0,3,1,2,7,5,4,6,9,8,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,8,6,4,5,2,3,1,7,0,10,9]⟩,⟨EFLM36Tree.T147.g1188,[11,12,0,3,1,2,7,4,5,6,9,8,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,8,6,4,5,2,1,7,3,0,10,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,true,false],[false,false,false,false,false,true,false]] 7 [152,144,144,144,132,131,128] [0,1,1,1,1,0,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N049

namespace EFLM36Bulk.D000N050
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1188,[11,12,0,1,3,2,7,5,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1188,[11,12,0,1,3,2,7,5,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,8,4,6,5,2,3,1,7,10,0,9]⟩,⟨EFLM36Tree.T147.g1188,[11,12,0,1,3,2,7,4,5,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,8,4,6,5,2,1,7,3,10,0,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,true,false],[false,false,false,false,true,false,false]] 7 [152,144,144,144,133,130,128] [0,1,1,1,0,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N050

namespace EFLM36Bulk.D000N051
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T155.g1253,[12,11,7,6,3,8,1,2,4,5,0,9,10]⟩,⟨EFLM36Tree.T155.g1255,[11,12,1,3,4,2,7,8,6,5,9,10,0]⟩,⟨EFLM36Tree.T155.g1255,[11,12,1,4,3,2,7,8,6,5,10,9,0]⟩,⟨EFLM36Tree.T155.g1255,[11,12,1,3,4,2,7,8,5,6,9,10,0]⟩,⟨EFLM36Tree.T155.g1255,[11,12,1,4,3,2,7,8,5,6,10,9,0]⟩,⟨EFLM36Tree.T153.g1236,[12,11,7,4,5,8,1,2,0,6,9,10,3]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,true,false],[false,true,false,false,false,false,false]] 7 [152,145,144,144,132,130,128] [0,0,1,1,1,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N051

namespace EFLM36Bulk.D000N060
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false]] 7 [144,144,144,144,130,129,128] [1,1,1,1,1,1,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true],[false,false,false,false,true,false],[false,false,false,true,false,false],[true,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N061.done,EFLM36Bulk.D000N062.done,EFLM36Bulk.D000N063.done,EFLM36Bulk.D000N064.done,True.intro⟩
end EFLM36Bulk.D000N060

namespace EFLM36Bulk.D000N065
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1187,[11,12,0,7,1,2,3,5,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1187,[11,12,0,7,1,2,3,5,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1249,[11,12,1,7,4,5,6,3,2,8,10,0,9]⟩,⟨EFLM36Tree.T147.g1187,[11,12,0,7,1,2,3,4,5,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1249,[11,12,1,7,4,5,6,2,8,3,10,0,9]⟩,⟨EFLM36Tree.T155.g1249,[11,12,1,7,4,5,2,8,6,3,10,0,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false]] 7 [144,144,144,144,131,128,128] [1,1,1,1,0,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N065

namespace EFLM36Bulk.D000N066
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T155.g1254,[11,12,1,7,3,2,8,6,4,5,9,0,10]⟩,⟨EFLM36Tree.T155.g1254,[11,12,1,7,3,2,8,4,6,5,9,10,0]⟩,⟨EFLM36Tree.T155.g1252,[11,12,1,7,4,2,8,6,3,5,10,0,9]⟩,⟨EFLM36Tree.T155.g1254,[11,12,1,7,3,2,8,4,5,6,9,10,0]⟩,⟨EFLM36Tree.T155.g1252,[11,12,1,7,4,2,8,6,5,3,10,0,9]⟩,⟨EFLM36Tree.T153.g1235,[11,12,0,6,4,1,7,5,2,8,9,10,3]⟩,⟨EFLM36Tree.T155.g1252,[11,12,1,7,4,2,8,5,6,3,10,0,9]⟩,⟨EFLM36Tree.T153.g1235,[11,12,0,6,4,1,7,2,8,5,9,10,3]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false]] 7 [145,144,144,144,130,128,128] [0,1,1,1,1,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N066

namespace EFLM36Bulk.D000N073
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false]] 7 [144,144,144,132,130,129,128] [1,1,1,1,1,1,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true],[false,false,false,false,true,false],[false,false,false,true,false,false],[false,false,true,false,false,false],[true,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N074.done,EFLM36Bulk.D000N075.done,EFLM36Bulk.D000N076.done,EFLM36Bulk.D000N077.done,EFLM36Bulk.D000N078.done,True.intro⟩
end EFLM36Bulk.D000N073
