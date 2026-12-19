module
public import EFL13.M36Bulk.H07B003
public import EFL13.M36Bulk.H07B004
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T147
public import EFL13.M36Tree.T148
public import EFL13.M36Tree.T149
public import EFL13.M36Tree.T150
public import EFL13.M36Tree.T153
public import EFL13.M36Tree.T154
public import EFL13.M36Tree.T155
public import EFL13.M36Tree.T156
@[expose] public section

namespace EFLM36Bulk.D006N005
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false]] 8 [80,80,72,68,66,65,64,64] [1,1,1,1,1,1,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false],[false,false,false,false,true,false,false],[false,false,false,true,false,false,false],[false,false,true,false,false,false,false],[false,true,false,false,false,false,false],[true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D006N006.done,EFLM36Bulk.D006N013.done,EFLM36Bulk.D006N014.done,EFLM36Bulk.D006N015.done,EFLM36Bulk.D006N016.done,EFLM36Bulk.D006N017.done,True.intro⟩
end EFLM36Bulk.D006N005

namespace EFLM36Bulk.D006N018
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T148.g1198,[12,2,3,5,6,4,7,8,9,11,10,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,2,4,5,6,3,7,8,10,11,9,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,2,4,5,6,7,3,8,10,11,0,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,2,5,6,3,7,10,8,11,9,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,2,5,6,7,3,10,8,11,0,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,7,5,6,2,3,10,0,11,8,9,1]⟩,⟨EFLM36Tree.T150.g1214,[12,7,2,3,4,5,6,0,9,10,11,8,1]⟩,⟨EFLM36Tree.T150.g1214,[12,7,3,5,6,2,4,0,10,11,9,8,1]⟩,⟨EFLM36Tree.T150.g1214,[12,3,7,5,6,2,4,10,0,11,9,8,1]⟩,⟨EFLM36Tree.T150.g1214,[12,7,3,5,6,4,2,0,10,11,9,8,1]⟩,⟨EFLM36Tree.T149.g1205,[12,1,3,5,6,4,2,9,10,11,0,7,8]⟩,⟨EFLM36Tree.T150.g1214,[12,3,7,5,6,4,2,10,0,11,9,8,1]⟩,⟨EFLM36Tree.T149.g1205,[12,1,3,5,6,2,4,9,10,11,0,7,8]⟩,⟨EFLM36Tree.T148.g1194,[12,3,4,5,6,0,7,9,10,11,1,2,8]⟩,⟨EFLM36Tree.T154.g1246,[12,3,7,4,5,2,8,10,1,11,0,6,9]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,true,false,false,false]] 8 [80,80,72,68,67,64,64,64] [1,1,1,1,0,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N018

namespace EFLM36Bulk.D006N019
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T148.g1198,[12,2,5,3,6,4,7,8,11,9,10,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,2,5,4,6,3,7,8,11,10,9,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,2,5,4,6,7,3,8,11,10,0,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,5,2,6,3,7,10,11,8,9,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,5,2,6,7,3,10,11,8,0,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,5,7,6,2,3,10,11,0,8,9,1]⟩,⟨EFLM36Tree.T150.g1214,[12,7,3,2,4,5,6,0,10,9,11,8,1]⟩,⟨EFLM36Tree.T150.g1214,[12,7,3,5,4,2,6,0,10,11,9,8,1]⟩,⟨EFLM36Tree.T150.g1214,[12,3,5,7,6,2,4,10,11,0,9,8,1]⟩,⟨EFLM36Tree.T150.g1214,[12,7,3,5,4,6,2,0,10,11,9,8,1]⟩,⟨EFLM36Tree.T149.g1205,[12,1,3,5,4,6,2,9,10,11,0,7,8]⟩,⟨EFLM36Tree.T150.g1214,[12,3,5,7,6,4,2,10,11,0,9,8,1]⟩,⟨EFLM36Tree.T149.g1205,[12,1,3,5,4,2,6,9,10,11,0,7,8]⟩,⟨EFLM36Tree.T148.g1194,[12,3,5,4,6,0,7,9,11,10,1,2,8]⟩,⟨EFLM36Tree.T154.g1246,[12,3,4,7,5,2,8,10,11,1,0,6,9]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false]] 8 [80,80,72,69,66,64,64,64] [1,1,1,0,1,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N019

namespace EFLM36Bulk.D006N020
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T148.g1198,[12,5,2,3,6,4,7,11,8,9,10,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,5,2,4,6,3,7,11,8,10,9,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,5,2,4,6,7,3,11,8,10,0,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,5,4,2,6,3,7,11,10,8,9,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,5,4,2,6,7,3,11,10,8,0,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,5,4,7,6,2,3,11,10,0,8,9,1]⟩,⟨EFLM36Tree.T150.g1214,[12,3,7,2,4,5,6,10,0,9,11,8,1]⟩,⟨EFLM36Tree.T150.g1214,[12,3,7,5,4,2,6,10,0,11,9,8,1]⟩,⟨EFLM36Tree.T150.g1214,[12,3,5,7,4,2,6,10,11,0,9,8,1]⟩,⟨EFLM36Tree.T150.g1214,[12,3,7,5,4,6,2,10,0,11,9,8,1]⟩,⟨EFLM36Tree.T149.g1205,[12,1,3,5,2,6,4,9,10,11,0,7,8]⟩,⟨EFLM36Tree.T150.g1214,[12,3,5,7,4,6,2,10,11,0,9,8,1]⟩,⟨EFLM36Tree.T149.g1205,[12,1,3,5,2,4,6,9,10,11,0,7,8]⟩,⟨EFLM36Tree.T148.g1194,[12,5,3,4,6,0,7,11,9,10,1,2,8]⟩,⟨EFLM36Tree.T154.g1246,[12,4,3,7,5,2,8,11,10,1,0,6,9]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,true,false,false,false,false,false]] 8 [80,80,73,68,66,64,64,64] [1,1,0,1,1,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N020

namespace EFLM36Bulk.D006N021
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1189,[12,2,5,6,0,7,3,8,10,11,9,1,4]⟩,⟨EFLM36Tree.T147.g1189,[12,2,5,3,0,7,6,8,10,9,11,1,4]⟩,⟨EFLM36Tree.T156.g1263,[12,6,5,4,2,8,7,0,11,10,1,9,3]⟩,⟨EFLM36Tree.T147.g1189,[12,2,3,5,0,7,6,8,9,10,11,1,4]⟩,⟨EFLM36Tree.T156.g1263,[12,6,4,5,2,8,7,0,10,11,1,9,3]⟩,⟨EFLM36Tree.T156.g1263,[12,6,4,7,2,8,5,0,10,1,11,9,3]⟩,⟨EFLM36Tree.T156.g1263,[12,4,6,5,2,8,7,10,0,11,1,9,3]⟩,⟨EFLM36Tree.T156.g1263,[12,4,6,7,2,8,5,10,0,1,11,9,3]⟩,⟨EFLM36Tree.T156.g1263,[12,4,7,6,2,8,5,10,1,0,11,9,3]⟩,⟨EFLM36Tree.T148.g1194,[12,3,4,5,0,7,6,9,10,11,1,2,8]⟩,⟨EFLM36Tree.T154.g1246,[12,3,7,4,2,8,5,10,1,11,0,6,9]⟩,⟨EFLM36Tree.T148.g1194,[12,3,5,4,0,7,6,9,11,10,1,2,8]⟩,⟨EFLM36Tree.T154.g1246,[12,3,4,7,2,8,5,10,11,1,0,6,9]⟩,⟨EFLM36Tree.T148.g1194,[12,5,3,4,0,7,6,11,9,10,1,2,8]⟩,⟨EFLM36Tree.T154.g1246,[12,4,3,7,2,8,5,11,10,1,0,6,9]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,80,72,68,66,64,64,64] [0,1,1,1,1,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N021

namespace EFLM36Bulk.D006N030
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1189,[12,2,0,7,5,6,3,8,10,11,9,1,4]⟩,⟨EFLM36Tree.T147.g1189,[12,2,0,7,5,3,6,8,10,9,11,1,4]⟩,⟨EFLM36Tree.T156.g1263,[12,6,2,8,5,4,7,0,11,10,1,9,3]⟩,⟨EFLM36Tree.T147.g1189,[12,2,0,7,3,5,6,8,9,10,11,1,4]⟩,⟨EFLM36Tree.T156.g1263,[12,6,2,8,4,5,7,0,10,11,1,9,3]⟩,⟨EFLM36Tree.T156.g1263,[12,6,2,8,4,7,5,0,10,1,11,9,3]⟩,⟨EFLM36Tree.T156.g1263,[12,4,2,8,6,5,7,10,0,11,1,9,3]⟩,⟨EFLM36Tree.T156.g1263,[12,4,2,8,6,7,5,10,0,1,11,9,3]⟩,⟨EFLM36Tree.T156.g1263,[12,4,2,8,7,6,5,10,1,0,11,9,3]⟩,⟨EFLM36Tree.T148.g1194,[12,3,0,7,4,5,6,9,10,11,1,2,8]⟩,⟨EFLM36Tree.T154.g1246,[12,3,2,8,7,4,5,10,1,11,0,6,9]⟩,⟨EFLM36Tree.T148.g1194,[12,3,0,7,5,4,6,9,11,10,1,2,8]⟩,⟨EFLM36Tree.T154.g1246,[12,3,2,8,4,7,5,10,11,1,0,6,9]⟩,⟨EFLM36Tree.T148.g1194,[12,5,0,7,3,4,6,11,9,10,1,2,8]⟩,⟨EFLM36Tree.T154.g1246,[12,4,2,8,3,7,5,11,10,1,0,6,9]⟩,⟨EFLM36Tree.T148.g1194,[12,3,0,7,5,6,4,9,11,10,1,2,8]⟩,⟨EFLM36Tree.T154.g1246,[12,3,2,8,4,5,7,10,11,1,0,6,9]⟩,⟨EFLM36Tree.T149.g1201,[12,3,0,7,5,6,4,10,11,1,8,9,2]⟩,⟨EFLM36Tree.T148.g1194,[12,5,0,7,3,6,4,11,9,10,1,2,8]⟩,⟨EFLM36Tree.T154.g1246,[12,4,2,8,3,5,7,11,10,1,0,6,9]⟩,⟨EFLM36Tree.T149.g1201,[12,3,0,7,5,4,6,10,11,1,8,9,2]⟩,⟨EFLM36Tree.T156.g1259,[12,6,1,7,5,2,8,0,11,9,4,3,10]⟩,⟨EFLM36Tree.T154.g1241,[12,4,1,7,5,2,8,10,11,3,0,6,9]⟩,⟨EFLM36Tree.T153.g1238,[12,5,1,7,6,2,8,11,0,3,9,10,4]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false]] 8 [80,80,72,65,64,64,64,64] [1,1,1,1,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N030

namespace EFLM36Bulk.D006N031
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T148.g1194,[12,5,0,7,6,3,4,11,9,10,1,2,8]⟩,⟨EFLM36Tree.T154.g1246,[12,4,2,8,5,3,7,11,10,1,0,6,9]⟩,⟨EFLM36Tree.T149.g1201,[12,3,0,7,4,5,6,10,11,1,8,9,2]⟩,⟨EFLM36Tree.T155.g1256,[12,4,1,7,5,2,8,11,0,6,9,10,3]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,true,false,false,false,false,false]] 8 [80,80,73,64,64,64,64,64] [1,1,0,2,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N031

namespace EFLM36Bulk.D006N032
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T156.g1259,[12,6,1,7,2,8,5,0,11,9,4,3,10]⟩,⟨EFLM36Tree.T154.g1241,[12,4,1,7,2,8,5,10,11,3,0,6,9]⟩,⟨EFLM36Tree.T153.g1238,[12,5,1,7,2,8,6,11,0,3,9,10,4]⟩,⟨EFLM36Tree.T155.g1256,[12,4,1,7,2,8,5,11,0,6,9,10,3]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,80,72,64,64,64,64,64] [0,1,1,2,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N032

namespace EFLM36Bulk.D006N036
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1189,[12,0,7,2,5,6,3,8,10,11,9,1,4]⟩,⟨EFLM36Tree.T147.g1189,[12,0,7,2,5,3,6,8,10,9,11,1,4]⟩,⟨EFLM36Tree.T156.g1263,[12,2,8,6,5,4,7,0,11,10,1,9,3]⟩,⟨EFLM36Tree.T147.g1189,[12,0,7,2,3,5,6,8,9,10,11,1,4]⟩,⟨EFLM36Tree.T156.g1263,[12,2,8,6,4,5,7,0,10,11,1,9,3]⟩,⟨EFLM36Tree.T156.g1263,[12,2,8,6,4,7,5,0,10,1,11,9,3]⟩,⟨EFLM36Tree.T156.g1263,[12,2,8,4,6,5,7,10,0,11,1,9,3]⟩,⟨EFLM36Tree.T156.g1263,[12,2,8,4,6,7,5,10,0,1,11,9,3]⟩,⟨EFLM36Tree.T156.g1263,[12,2,8,4,7,6,5,10,1,0,11,9,3]⟩,⟨EFLM36Tree.T148.g1194,[12,0,7,3,4,5,6,9,10,11,1,2,8]⟩,⟨EFLM36Tree.T154.g1246,[12,2,8,3,7,4,5,10,1,11,0,6,9]⟩,⟨EFLM36Tree.T148.g1194,[12,0,7,3,5,4,6,9,11,10,1,2,8]⟩,⟨EFLM36Tree.T154.g1246,[12,2,8,3,4,7,5,10,11,1,0,6,9]⟩,⟨EFLM36Tree.T148.g1194,[12,0,7,5,3,4,6,11,9,10,1,2,8]⟩,⟨EFLM36Tree.T154.g1246,[12,2,8,4,3,7,5,11,10,1,0,6,9]⟩,⟨EFLM36Tree.T148.g1194,[12,0,7,3,5,6,4,9,11,10,1,2,8]⟩,⟨EFLM36Tree.T154.g1246,[12,2,8,3,4,5,7,10,11,1,0,6,9]⟩,⟨EFLM36Tree.T149.g1201,[12,0,7,3,5,6,4,10,11,1,8,9,2]⟩,⟨EFLM36Tree.T148.g1194,[12,0,7,5,3,6,4,11,9,10,1,2,8]⟩,⟨EFLM36Tree.T154.g1246,[12,2,8,4,3,5,7,11,10,1,0,6,9]⟩,⟨EFLM36Tree.T149.g1201,[12,0,7,3,5,4,6,10,11,1,8,9,2]⟩,⟨EFLM36Tree.T156.g1259,[12,1,7,6,5,2,8,0,11,9,4,3,10]⟩,⟨EFLM36Tree.T154.g1241,[12,1,7,4,5,2,8,10,11,3,0,6,9]⟩,⟨EFLM36Tree.T153.g1238,[12,1,7,5,6,2,8,11,0,3,9,10,4]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,false,true,false,false,false,false]] 8 [80,80,66,65,64,64,64,64] [1,1,1,1,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N036

namespace EFLM36Bulk.D006N037
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T148.g1194,[12,0,7,5,6,3,4,11,9,10,1,2,8]⟩,⟨EFLM36Tree.T154.g1246,[12,2,8,4,5,3,7,11,10,1,0,6,9]⟩,⟨EFLM36Tree.T149.g1201,[12,0,7,3,4,5,6,10,11,1,8,9,2]⟩,⟨EFLM36Tree.T155.g1256,[12,1,7,4,5,2,8,11,0,6,9,10,3]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,true,false,false,false,false,false]] 8 [80,80,67,64,64,64,64,64] [1,1,0,2,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N037

namespace EFLM36Bulk.D006N038
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T156.g1259,[12,1,7,6,2,8,5,0,11,9,4,3,10]⟩,⟨EFLM36Tree.T154.g1241,[12,1,7,4,2,8,5,10,11,3,0,6,9]⟩,⟨EFLM36Tree.T153.g1238,[12,1,7,5,2,8,6,11,0,3,9,10,4]⟩,⟨EFLM36Tree.T155.g1256,[12,1,7,4,2,8,5,11,0,6,9,10,3]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,80,66,64,64,64,64,64] [0,1,1,2,2,2,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N038

namespace EFLM36Bulk.D007N011
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false]] 8 [80,80,80,72,72,65,64,0] [1,1,1,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false],[false,false,false,false,true,false,false],[false,false,true,false,false,false,false],[true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N012.done,EFLM36Bulk.D007N013.done,EFLM36Bulk.D007N014.done,EFLM36Bulk.D007N015.done,True.intro⟩
end EFLM36Bulk.D007N011
