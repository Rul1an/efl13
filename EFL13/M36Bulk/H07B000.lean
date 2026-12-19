module
public import EFL13.M36Bulk.H06B000
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T147
public import EFL13.M36Tree.T153
public import EFL13.M36Tree.T155
@[expose] public section

namespace EFLM36Bulk.D000N006
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1185,[12,11,2,4,5,6,3,1,0,7,8,9,10]⟩,⟨EFLM36Tree.T147.g1185,[12,11,2,4,5,6,3,0,7,1,8,9,10]⟩,⟨EFLM36Tree.T147.g1185,[12,11,2,4,5,6,1,3,0,7,8,9,10]⟩,⟨EFLM36Tree.T147.g1185,[12,11,2,4,5,6,1,0,7,3,8,9,10]⟩,⟨EFLM36Tree.T147.g1185,[12,11,2,4,5,6,0,7,3,1,8,9,10]⟩,⟨EFLM36Tree.T147.g1185,[12,11,2,4,5,6,0,7,1,3,8,9,10]⟩,⟨EFLM36Tree.T155.g1251,[12,11,6,3,4,5,1,7,2,8,0,9,10]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[false,false,false,false,false,false,false,true],[false,false,false,false,false,false,true]] 7 [144,144,144,144,136,132,131] [1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N006

namespace EFLM36Bulk.D000N007
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1185,[12,11,2,5,4,6,3,1,0,7,8,10,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,2,5,4,6,3,0,7,1,8,10,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,2,5,4,6,1,3,0,7,8,10,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,2,5,4,6,1,0,7,3,8,10,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,2,5,4,6,0,7,3,1,8,10,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,2,5,4,6,0,7,1,3,8,10,9]⟩,⟨EFLM36Tree.T155.g1251,[12,11,6,4,3,5,1,7,2,8,0,10,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[false,false,false,false,false,false,false,true],[false,false,false,false,false,true,false]] 7 [144,144,144,144,136,133,130] [1,1,1,1,1,0,1] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N007

namespace EFLM36Bulk.D000N008
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1185,[12,11,5,2,4,6,3,1,0,7,10,8,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,5,2,4,6,3,0,7,1,10,8,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,5,2,4,6,1,3,0,7,10,8,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,5,2,4,6,1,0,7,3,10,8,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,5,2,4,6,0,7,3,1,10,8,9]⟩,⟨EFLM36Tree.T147.g1185,[12,11,5,2,4,6,0,7,1,3,10,8,9]⟩,⟨EFLM36Tree.T155.g1251,[12,11,4,6,3,5,1,7,2,8,10,0,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[false,false,false,false,false,false,false,true],[false,false,false,false,true,false,false]] 7 [144,144,144,144,137,132,130] [1,1,1,1,0,1,1] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N008

namespace EFLM36Bulk.D000N009
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1186,[11,12,1,3,5,0,7,6,4,2,8,9,10]⟩,⟨EFLM36Tree.T147.g1186,[11,12,1,3,5,0,7,6,2,4,8,9,10]⟩,⟨EFLM36Tree.T155.g1252,[12,11,6,3,5,8,2,4,1,7,0,9,10]⟩,⟨EFLM36Tree.T147.g1186,[11,12,1,3,5,0,7,4,6,2,8,9,10]⟩,⟨EFLM36Tree.T147.g1186,[11,12,1,3,5,0,7,4,2,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1252,[12,11,6,5,3,8,2,4,1,7,0,10,9]⟩,⟨EFLM36Tree.T147.g1186,[11,12,1,3,5,0,7,2,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1186,[11,12,1,3,5,0,7,2,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1252,[12,11,5,6,3,8,2,4,1,7,10,0,9]⟩,⟨EFLM36Tree.T155.g1252,[12,11,6,3,5,8,2,1,7,4,0,9,10]⟩,⟨EFLM36Tree.T155.g1252,[12,11,6,5,3,8,2,1,7,4,0,10,9]⟩,⟨EFLM36Tree.T155.g1252,[12,11,5,6,3,8,2,1,7,4,10,0,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[false,false,false,false,false,false,false,true],[true,false,false,false,false,false,false]] 7 [145,144,144,144,136,132,130] [0,1,1,1,1,1,1] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N009

namespace EFLM36Bulk.D000N013
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1186,[11,12,1,3,0,5,7,6,4,2,8,9,10]⟩,⟨EFLM36Tree.T147.g1186,[11,12,1,3,0,5,7,6,2,4,8,9,10]⟩,⟨EFLM36Tree.T155.g1252,[12,11,6,3,8,5,2,4,1,7,0,9,10]⟩,⟨EFLM36Tree.T147.g1186,[11,12,1,3,0,5,7,4,6,2,8,9,10]⟩,⟨EFLM36Tree.T147.g1186,[11,12,1,3,0,5,7,4,2,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1252,[12,11,6,5,8,3,2,4,1,7,0,10,9]⟩,⟨EFLM36Tree.T147.g1186,[11,12,1,3,0,5,7,2,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1186,[11,12,1,3,0,5,7,2,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1252,[12,11,5,6,8,3,2,4,1,7,10,0,9]⟩,⟨EFLM36Tree.T155.g1252,[12,11,6,3,8,5,2,1,7,4,0,9,10]⟩,⟨EFLM36Tree.T155.g1252,[12,11,6,5,8,3,2,1,7,4,0,10,9]⟩,⟨EFLM36Tree.T155.g1252,[12,11,5,6,8,3,2,1,7,4,10,0,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true]] 7 [146,144,144,144,136,132,129] [0,1,1,1,1,1,1] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N013

namespace EFLM36Bulk.D000N014
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1188,[11,12,3,1,0,2,7,5,6,4,9,8,10]⟩,⟨EFLM36Tree.T147.g1188,[11,12,3,1,0,2,7,5,4,6,9,8,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,6,4,8,5,2,3,1,7,0,10,9]⟩,⟨EFLM36Tree.T147.g1188,[11,12,3,1,0,2,7,4,5,6,9,8,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,6,4,8,5,2,1,7,3,0,10,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[false,true,false,false,false,false,false,false],[false,false,false,false,false,true,false]] 7 [146,144,144,144,136,133,128] [0,1,1,1,1,0,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N014

namespace EFLM36Bulk.D000N015
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1188,[11,12,1,3,0,2,7,5,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1188,[11,12,1,3,0,2,7,5,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,4,6,8,5,2,3,1,7,10,0,9]⟩,⟨EFLM36Tree.T147.g1188,[11,12,1,3,0,2,7,4,5,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,4,6,8,5,2,1,7,3,10,0,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[false,true,false,false,false,false,false,false],[false,false,false,false,true,false,false]] 7 [146,144,144,144,137,132,128] [0,1,1,1,0,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N015

namespace EFLM36Bulk.D000N016
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T155.g1253,[12,11,6,3,7,8,1,2,4,5,0,9,10]⟩,⟨EFLM36Tree.T155.g1255,[11,12,3,4,1,2,7,8,6,5,9,10,0]⟩,⟨EFLM36Tree.T155.g1255,[11,12,4,3,1,2,7,8,6,5,10,9,0]⟩,⟨EFLM36Tree.T155.g1255,[11,12,3,4,1,2,7,8,5,6,9,10,0]⟩,⟨EFLM36Tree.T155.g1255,[11,12,4,3,1,2,7,8,5,6,10,9,0]⟩,⟨EFLM36Tree.T153.g1236,[12,11,4,5,7,8,1,2,0,6,9,10,3]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[false,true,false,false,false,false,false,false],[false,true,false,false,false,false,false]] 7 [146,145,144,144,136,132,128] [0,0,1,1,1,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N016

namespace EFLM36Bulk.D000N018
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[true,false,false,false,false,false,false,false],[false,false,false,false,false,false,false]] 7 [144,144,144,144,136,132,128] [1,1,1,1,1,1,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true],[false,false,false,false,true,false],[false,false,false,true,false,false],[true,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N019.done,EFLM36Bulk.D000N020.done,EFLM36Bulk.D000N021.done,EFLM36Bulk.D000N022.done,True.intro⟩
end EFLM36Bulk.D000N018

namespace EFLM36Bulk.D000N029
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1186,[11,12,1,0,3,5,7,6,4,2,8,9,10]⟩,⟨EFLM36Tree.T147.g1186,[11,12,1,0,3,5,7,6,2,4,8,9,10]⟩,⟨EFLM36Tree.T155.g1252,[12,11,6,8,3,5,2,4,1,7,0,9,10]⟩,⟨EFLM36Tree.T147.g1186,[11,12,1,0,3,5,7,4,6,2,8,9,10]⟩,⟨EFLM36Tree.T147.g1186,[11,12,1,0,3,5,7,4,2,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1252,[12,11,6,8,5,3,2,4,1,7,0,10,9]⟩,⟨EFLM36Tree.T147.g1186,[11,12,1,0,3,5,7,2,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1186,[11,12,1,0,3,5,7,2,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1252,[12,11,5,8,6,3,2,4,1,7,10,0,9]⟩,⟨EFLM36Tree.T155.g1252,[12,11,6,8,3,5,2,1,7,4,0,9,10]⟩,⟨EFLM36Tree.T155.g1252,[12,11,6,8,5,3,2,1,7,4,0,10,9]⟩,⟨EFLM36Tree.T155.g1252,[12,11,5,8,6,3,2,1,7,4,10,0,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false],[false,false,false,false,false,false,true]] 7 [148,144,144,144,136,130,129] [0,1,1,1,1,1,1] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N029

namespace EFLM36Bulk.D000N030
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1188,[11,12,3,0,1,2,7,5,6,4,9,8,10]⟩,⟨EFLM36Tree.T147.g1188,[11,12,3,0,1,2,7,5,4,6,9,8,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,6,8,4,5,2,3,1,7,0,10,9]⟩,⟨EFLM36Tree.T147.g1188,[11,12,3,0,1,2,7,4,5,6,9,8,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,6,8,4,5,2,1,7,3,0,10,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false],[false,false,false,false,false,true,false]] 7 [148,144,144,144,136,131,128] [0,1,1,1,1,0,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N030

namespace EFLM36Bulk.D000N031
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1188,[11,12,1,0,3,2,7,5,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1188,[11,12,1,0,3,2,7,5,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,4,8,6,5,2,3,1,7,10,0,9]⟩,⟨EFLM36Tree.T147.g1188,[11,12,1,0,3,2,7,4,5,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1254,[12,11,4,8,6,5,2,1,7,3,10,0,9]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false],[false,false,false,false,true,false,false]] 7 [148,144,144,144,137,130,128] [0,1,1,1,0,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N031
