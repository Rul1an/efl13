module
public import EFL13.M36Bulk.H07B000
public import EFL13.M36Bulk.H07B001
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T147
public import EFL13.M36Tree.T153
public import EFL13.M36Tree.T155
@[expose] public section

namespace EFLM36Bulk.D000N005
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[false,false,false,false,false,false,false,true]] 8 [80,72,72,72,72,68,66,65] [1,1,1,1,1,1,1,1] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true],[false,false,false,false,false,true,false],[false,false,false,false,true,false,false],[true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N006.done,EFLM36Bulk.D000N007.done,EFLM36Bulk.D000N008.done,EFLM36Bulk.D000N009.done,True.intro⟩
end EFLM36Bulk.D000N005

namespace EFLM36Bulk.D000N010
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1185,[12,11,2,5,6,4,3,1,0,7,8,10,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,2,5,6,4,3,0,7,1,8,10,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,2,5,6,4,1,3,0,7,8,10,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,2,5,6,4,1,0,7,3,8,10,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,2,5,6,4,0,7,3,1,8,10,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,2,5,6,4,0,7,1,3,8,10,9]⟩,⟨EFLM36Tree.T155.g1251,[12,11,6,4,5,3,1,7,2,8,0,10,9]⟩,⟨EFLM36Tree.T147.g1187,[12,11,3,5,6,4,1,2,0,7,9,10,8]⟩,⟨EFLM36Tree.T147.g1187,[12,11,3,5,6,4,1,0,7,2,9,10,8]⟩,⟨EFLM36Tree.T147.g1187,[12,11,3,5,6,4,0,7,1,2,9,10,8]⟩,⟨EFLM36Tree.T147.g1188,[11,12,3,1,2,0,7,5,6,4,9,8,10]⟩,⟨EFLM36Tree.T147.g1188,[11,12,3,1,2,0,7,5,4,6,9,8,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,6,4,5,8,2,3,1,7,0,10,9]⟩,⟨EFLM36Tree.T147.g1188,[11,12,3,1,2,0,7,4,5,6,9,8,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,6,4,5,8,2,1,7,3,0,10,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[false,false,false,false,false,false,true,false]] 8 [80,72,72,72,72,68,67,64] [1,1,1,1,1,1,0,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N010

namespace EFLM36Bulk.D000N011
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1185,[12,11,5,2,6,4,3,1,0,7,10,8,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,5,2,6,4,3,0,7,1,10,8,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,5,2,6,4,1,3,0,7,10,8,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,5,2,6,4,1,0,7,3,10,8,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,5,2,6,4,0,7,3,1,10,8,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,5,2,6,4,0,7,1,3,10,8,9]⟩,⟨EFLM36Tree.T155.g1251,[12,11,4,6,5,3,1,7,2,8,10,0,9]⟩,⟨EFLM36Tree.T147.g1187,[12,11,3,5,4,6,1,2,0,7,9,10,8]⟩,⟨EFLM36Tree.T147.g1187,[12,11,3,5,4,6,1,0,7,2,9,10,8]⟩,⟨EFLM36Tree.T147.g1187,[12,11,3,5,4,6,0,7,1,2,9,10,8]⟩,⟨EFLM36Tree.T147.g1188,[11,12,1,3,2,0,7,5,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1188,[11,12,1,3,2,0,7,5,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,4,6,5,8,2,3,1,7,10,0,9]⟩,⟨EFLM36Tree.T147.g1188,[11,12,1,3,2,0,7,4,5,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,4,6,5,8,2,1,7,3,10,0,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[false,false,false,false,false,true,false,false]] 8 [80,72,72,72,72,69,66,64] [1,1,1,1,1,0,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N011

namespace EFLM36Bulk.D000N012
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[false,true,false,false,false,false,false,false]] 8 [80,73,72,72,72,68,66,64] [1,0,1,1,1,1,1,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true],[false,false,false,false,false,true,false],[false,false,false,false,true,false,false],[false,true,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N013.done,EFLM36Bulk.D000N014.done,EFLM36Bulk.D000N015.done,EFLM36Bulk.D000N016.done,True.intro⟩
end EFLM36Bulk.D000N012

namespace EFLM36Bulk.D000N017
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[true,false,false,false,false,false,false,false]] 8 [81,72,72,72,72,68,66,64] [0,1,1,1,1,1,1,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N018.done,True.intro⟩
end EFLM36Bulk.D000N017

namespace EFLM36Bulk.D000N024
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1185,[12,11,5,6,2,4,3,1,0,7,10,8,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,5,6,2,4,3,0,7,1,10,8,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,5,6,2,4,1,3,0,7,10,8,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,5,6,2,4,1,0,7,3,10,8,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,5,6,2,4,0,7,3,1,10,8,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,5,6,2,4,0,7,1,3,10,8,9]⟩,⟨EFLM36Tree.T155.g1251,[12,11,4,5,6,3,1,7,2,8,10,0,9]⟩,⟨EFLM36Tree.T147.g1187,[12,11,3,4,5,6,1,2,0,7,9,10,8]⟩,⟨EFLM36Tree.T147.g1187,[12,11,3,4,5,6,1,0,7,2,9,10,8]⟩,⟨EFLM36Tree.T147.g1187,[12,11,3,4,5,6,0,7,1,2,9,10,8]⟩,⟨EFLM36Tree.T147.g1188,[11,12,1,2,3,0,7,5,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1188,[11,12,1,2,3,0,7,5,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,4,5,6,8,2,3,1,7,10,0,9]⟩,⟨EFLM36Tree.T147.g1188,[11,12,1,2,3,0,7,4,5,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,4,5,6,8,2,1,7,3,10,0,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,true,false]] 8 [80,72,72,72,72,70,65,64] [1,1,1,1,1,0,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N024

namespace EFLM36Bulk.D000N025
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1188,[11,12,1,2,0,3,7,5,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1188,[11,12,1,2,0,3,7,5,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,4,5,8,6,2,3,1,7,10,0,9]⟩,⟨EFLM36Tree.T147.g1188,[11,12,1,2,0,3,7,4,5,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,4,5,8,6,2,1,7,3,10,0,9]⟩,⟨EFLM36Tree.T155.g1253,[11,12,4,5,1,2,7,8,6,3,10,0,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,true,false,false],[false,true,false,false,false,false,false,false]] 8 [80,73,72,72,72,70,64,64] [1,0,1,1,1,0,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N025

namespace EFLM36Bulk.D000N026
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1187,[11,12,1,2,0,7,3,5,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1187,[11,12,1,2,0,7,3,5,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1249,[11,12,4,5,1,7,6,3,2,8,10,0,9]⟩,⟨EFLM36Tree.T147.g1187,[11,12,1,2,0,7,3,4,5,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1249,[11,12,4,5,1,7,6,2,8,3,10,0,9]⟩,⟨EFLM36Tree.T155.g1249,[11,12,4,5,1,7,2,8,6,3,10,0,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false]] 8 [81,72,72,72,72,70,64,64] [0,1,1,1,1,0,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N026

namespace EFLM36Bulk.D000N028
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false]] 8 [80,74,72,72,72,68,65,64] [1,0,1,1,1,1,1,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true],[false,false,false,false,false,true,false],[false,false,false,false,true,false,false],[false,true,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N029.done,EFLM36Bulk.D000N030.done,EFLM36Bulk.D000N031.done,EFLM36Bulk.D000N032.done,True.intro⟩
end EFLM36Bulk.D000N028

namespace EFLM36Bulk.D000N033
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1188,[11,12,1,0,2,3,7,5,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1188,[11,12,1,0,2,3,7,5,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,4,8,5,6,2,3,1,7,10,0,9]⟩,⟨EFLM36Tree.T147.g1188,[11,12,1,0,2,3,7,4,5,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,4,8,5,6,2,1,7,3,10,0,9]⟩,⟨EFLM36Tree.T155.g1253,[11,12,4,1,5,2,7,8,6,3,10,0,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false]] 8 [80,74,72,72,72,69,64,64] [1,0,1,1,1,0,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N033

namespace EFLM36Bulk.D000N034
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T155.g1253,[12,11,6,7,8,3,1,2,4,5,0,9,10]⟩,⟨EFLM36Tree.T155.g1255,[11,12,3,1,2,4,7,8,6,5,9,10,0]⟩,⟨EFLM36Tree.T155.g1255,[11,12,4,1,2,3,7,8,6,5,10,9,0]⟩,⟨EFLM36Tree.T155.g1255,[11,12,3,1,2,4,7,8,5,6,9,10,0]⟩,⟨EFLM36Tree.T155.g1255,[11,12,4,1,2,3,7,8,5,6,10,9,0]⟩,⟨EFLM36Tree.T153.g1236,[12,11,4,7,8,5,1,2,0,6,9,10,3]⟩,⟨EFLM36Tree.T155.g1253,[11,12,4,1,2,5,7,8,6,3,10,0,9]⟩,⟨EFLM36Tree.T153.g1237,[11,12,4,0,1,2,6,7,8,5,9,10,3]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false,false,false],[false,false,true,false,false,false,false,false]] 8 [80,74,73,72,72,68,64,64] [1,0,0,1,1,1,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N034

namespace EFLM36Bulk.D000N035
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T155.g1254,[11,12,3,2,1,7,8,6,4,5,9,0,10]⟩,⟨EFLM36Tree.T155.g1254,[11,12,3,2,1,7,8,4,6,5,9,10,0]⟩,⟨EFLM36Tree.T155.g1252,[11,12,4,2,1,7,8,6,3,5,10,0,9]⟩,⟨EFLM36Tree.T155.g1254,[11,12,3,2,1,7,8,4,5,6,9,10,0]⟩,⟨EFLM36Tree.T155.g1252,[11,12,4,2,1,7,8,6,5,3,10,0,9]⟩,⟨EFLM36Tree.T153.g1235,[11,12,4,1,0,6,7,5,2,8,9,10,3]⟩,⟨EFLM36Tree.T155.g1252,[11,12,4,2,1,7,8,5,6,3,10,0,9]⟩,⟨EFLM36Tree.T153.g1235,[11,12,4,1,0,6,7,2,8,5,9,10,3]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,74,72,72,72,68,64,64] [0,0,1,1,1,1,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N035
