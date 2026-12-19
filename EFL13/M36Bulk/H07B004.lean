module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T112
public import EFL13.M36Tree.T114
public import EFL13.M36Tree.T115
public import EFL13.M36Tree.T118
public import EFL13.M36Tree.T120
public import EFL13.M36Tree.T121
public import EFL13.M36Tree.T125
public import EFL13.M36Tree.T126
public import EFL13.M36Tree.T147
public import EFL13.M36Tree.T148
public import EFL13.M36Tree.T150
public import EFL13.M36Tree.T156
@[expose] public section

namespace EFLM36Bulk.D006N015
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T148.g1198,[12,2,5,3,4,6,7,8,11,9,10,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,2,5,4,3,6,7,8,11,10,9,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,2,5,4,7,6,3,8,11,10,0,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,5,2,3,6,7,10,11,8,9,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,5,2,7,6,3,10,11,8,0,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,4,5,7,2,6,3,10,11,0,8,9,1]⟩,⟨EFLM36Tree.T150.g1214,[12,7,3,2,5,4,6,0,10,9,11,8,1]⟩,⟨EFLM36Tree.T150.g1214,[12,7,3,5,2,4,6,0,10,11,9,8,1]⟩,⟨EFLM36Tree.T150.g1214,[12,3,5,7,2,6,4,10,11,0,9,8,1]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false]] 7 [160,144,137,132,130,128,128] [1,1,0,1,1,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N015

namespace EFLM36Bulk.D006N016
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T148.g1198,[12,5,2,3,4,6,7,11,8,9,10,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,5,2,4,3,6,7,11,8,10,9,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,5,2,4,7,6,3,11,8,10,0,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,5,4,2,3,6,7,11,10,8,9,0,1]⟩,⟨EFLM36Tree.T148.g1198,[12,5,4,2,7,6,3,11,10,8,0,9,1]⟩,⟨EFLM36Tree.T148.g1198,[12,5,4,7,2,6,3,11,10,0,8,9,1]⟩,⟨EFLM36Tree.T150.g1214,[12,3,7,2,5,4,6,10,0,9,11,8,1]⟩,⟨EFLM36Tree.T150.g1214,[12,3,7,5,2,4,6,10,0,11,9,8,1]⟩,⟨EFLM36Tree.T150.g1214,[12,3,5,7,2,4,6,10,11,0,9,8,1]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,true,false,false,false,false,false]] 7 [160,145,136,132,130,128,128] [1,0,1,1,1,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N016

namespace EFLM36Bulk.D006N017
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1189,[12,2,5,6,3,0,7,8,10,11,9,1,4]⟩,⟨EFLM36Tree.T147.g1189,[12,2,5,3,6,0,7,8,10,9,11,1,4]⟩,⟨EFLM36Tree.T156.g1263,[12,6,5,4,7,2,8,0,11,10,1,9,3]⟩,⟨EFLM36Tree.T147.g1189,[12,2,3,5,6,0,7,8,9,10,11,1,4]⟩,⟨EFLM36Tree.T156.g1263,[12,6,4,5,7,2,8,0,10,11,1,9,3]⟩,⟨EFLM36Tree.T156.g1263,[12,6,4,7,5,2,8,0,10,1,11,9,3]⟩,⟨EFLM36Tree.T156.g1263,[12,4,6,5,7,2,8,10,0,11,1,9,3]⟩,⟨EFLM36Tree.T156.g1263,[12,4,6,7,5,2,8,10,0,1,11,9,3]⟩,⟨EFLM36Tree.T156.g1263,[12,4,7,6,5,2,8,10,1,0,11,9,3]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false]] 7 [161,144,136,132,130,128,128] [0,1,1,1,1,2,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D006N017

namespace EFLM36Bulk.D007N012
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g908,[11,10,5,6,1,3,4,2,0,7,8,9,12]⟩,⟨EFLM36Tree.T112.g909,[11,10,5,6,2,3,4,7,0,1,8,9,12]⟩,⟨EFLM36Tree.T112.g908,[11,10,5,6,1,3,2,4,0,7,8,9,12]⟩,⟨EFLM36Tree.T112.g909,[11,10,5,6,3,2,4,7,0,1,9,8,12]⟩,⟨EFLM36Tree.T112.g909,[11,10,5,6,2,3,7,4,0,1,8,9,12]⟩,⟨EFLM36Tree.T112.g909,[11,10,5,6,3,2,7,4,0,1,9,8,12]⟩,⟨EFLM36Tree.T118.g959,[11,10,4,5,3,6,7,8,1,2,9,0,12]⟩,⟨EFLM36Tree.T112.g906,[11,10,5,6,2,4,0,7,3,1,8,9,12]⟩,⟨EFLM36Tree.T112.g906,[11,10,5,6,2,4,0,7,1,3,8,9,12]⟩,⟨EFLM36Tree.T118.g957,[11,10,4,5,3,6,2,8,1,7,9,0,12]⟩]
theorem done : Node [[false,true,true,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false]] 7 [160,160,144,144,130,129,0] [1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N012

namespace EFLM36Bulk.D007N013
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g908,[11,10,5,6,1,2,3,4,0,7,8,9,12]⟩,⟨EFLM36Tree.T112.g909,[11,10,5,6,3,4,2,7,0,1,9,8,12]⟩,⟨EFLM36Tree.T112.g909,[11,10,5,6,3,4,7,2,0,1,9,8,12]⟩,⟨EFLM36Tree.T112.g907,[11,10,5,6,3,4,0,7,1,2,9,8,12]⟩]
theorem done : Node [[false,true,true,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false]] 7 [160,160,144,144,131,128,0] [1,1,1,1,0,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N013

namespace EFLM36Bulk.D007N014
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g909,[11,10,5,6,2,7,3,4,0,1,8,9,12]⟩,⟨EFLM36Tree.T112.g909,[11,10,5,6,3,7,2,4,0,1,9,8,12]⟩,⟨EFLM36Tree.T118.g959,[11,10,4,5,3,7,6,8,1,2,9,0,12]⟩,⟨EFLM36Tree.T112.g909,[11,10,5,6,3,7,4,2,0,1,9,8,12]⟩,⟨EFLM36Tree.T118.g959,[11,10,4,5,3,7,8,6,1,2,9,0,12]⟩,⟨EFLM36Tree.T118.g958,[11,10,4,5,6,7,2,8,1,3,0,9,12]⟩]
theorem done : Node [[false,true,true,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false]] 7 [160,160,145,144,130,128,0] [1,1,0,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N014

namespace EFLM36Bulk.D007N015
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g906,[11,10,5,6,2,0,7,4,3,1,8,9,12]⟩,⟨EFLM36Tree.T112.g906,[11,10,5,6,2,0,7,4,1,3,8,9,12]⟩,⟨EFLM36Tree.T118.g957,[11,10,4,5,3,2,8,6,1,7,9,0,12]⟩,⟨EFLM36Tree.T112.g907,[11,10,5,6,3,0,7,4,1,2,9,8,12]⟩,⟨EFLM36Tree.T118.g958,[11,10,4,5,6,2,8,7,1,3,0,9,12]⟩]
theorem done : Node [[false,true,true,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false]] 7 [161,160,144,144,130,128,0] [0,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N015

namespace EFLM36Bulk.D007N052
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T114.g928,[11,10,6,1,3,4,5,2,0,7,8,9,12]⟩,⟨EFLM36Tree.T114.g928,[11,10,6,1,3,4,5,0,2,7,8,9,12]⟩,⟨EFLM36Tree.T126.g1017,[11,10,5,2,6,3,4,1,7,8,0,9,12]⟩,⟨EFLM36Tree.T114.g928,[11,10,6,1,4,3,5,2,0,7,9,8,12]⟩,⟨EFLM36Tree.T114.g928,[11,10,6,1,4,3,5,0,2,7,9,8,12]⟩,⟨EFLM36Tree.T126.g1017,[11,10,5,2,3,6,4,1,7,8,9,0,12]⟩,⟨EFLM36Tree.T114.g928,[11,10,6,4,1,3,5,2,0,9,7,8,12]⟩,⟨EFLM36Tree.T114.g928,[11,10,6,4,1,3,5,0,2,9,7,8,12]⟩,⟨EFLM36Tree.T126.g1017,[11,10,5,3,2,6,4,1,7,9,8,0,12]⟩,⟨EFLM36Tree.T126.g1018,[11,10,5,2,6,4,7,1,3,8,0,9,12]⟩,⟨EFLM36Tree.T126.g1018,[11,10,5,2,4,6,7,1,3,8,9,0,12]⟩,⟨EFLM36Tree.T126.g1018,[11,10,5,4,2,6,7,1,3,9,8,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false]] 7 [160,144,144,132,130,129,0] [1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N052

namespace EFLM36Bulk.D007N053
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T114.g928,[11,10,6,1,4,5,3,2,0,7,9,8,12]⟩,⟨EFLM36Tree.T114.g928,[11,10,6,1,4,5,3,0,2,7,9,8,12]⟩,⟨EFLM36Tree.T126.g1017,[11,10,5,2,3,4,6,1,7,8,9,0,12]⟩,⟨EFLM36Tree.T115.g929,[11,10,6,2,4,5,3,0,1,8,9,7,12]⟩,⟨EFLM36Tree.T126.g1019,[11,10,5,6,3,4,7,1,2,0,9,8,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false]] 7 [160,144,144,132,131,128,0] [1,1,1,1,0,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N053

namespace EFLM36Bulk.D007N054
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T114.g928,[11,10,6,4,1,5,3,2,0,9,7,8,12]⟩,⟨EFLM36Tree.T114.g928,[11,10,6,4,1,5,3,0,2,9,7,8,12]⟩,⟨EFLM36Tree.T126.g1017,[11,10,5,3,2,4,6,1,7,9,8,0,12]⟩,⟨EFLM36Tree.T115.g929,[11,10,6,2,4,3,5,0,1,8,9,7,12]⟩,⟨EFLM36Tree.T126.g1019,[11,10,5,3,6,4,7,1,2,9,0,8,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false]] 7 [160,144,144,133,130,128,0] [1,1,1,0,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N054

namespace EFLM36Bulk.D007N055
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T126.g1018,[11,10,5,2,6,7,4,1,3,8,0,9,12]⟩,⟨EFLM36Tree.T126.g1018,[11,10,5,2,4,7,6,1,3,8,9,0,12]⟩,⟨EFLM36Tree.T126.g1018,[11,10,5,4,2,7,6,1,3,9,8,0,12]⟩,⟨EFLM36Tree.T126.g1019,[11,10,5,6,3,7,4,1,2,0,9,8,12]⟩,⟨EFLM36Tree.T126.g1019,[11,10,5,3,6,7,4,1,2,9,0,8,12]⟩,⟨EFLM36Tree.T121.g977,[11,10,5,3,4,6,7,0,1,8,9,2,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[false,true,false,false,false,false,false]] 7 [160,145,144,132,130,128,0] [1,0,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N055

namespace EFLM36Bulk.D007N056
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T125.g1014,[11,10,5,2,6,1,7,3,4,8,0,9,12]⟩,⟨EFLM36Tree.T125.g1016,[11,10,5,6,4,1,7,2,3,0,9,8,12]⟩,⟨EFLM36Tree.T125.g1016,[11,10,5,4,6,1,7,2,3,9,0,8,12]⟩,⟨EFLM36Tree.T125.g1016,[11,10,5,6,4,1,7,3,2,0,9,8,12]⟩,⟨EFLM36Tree.T125.g1016,[11,10,5,4,6,1,7,3,2,9,0,8,12]⟩,⟨EFLM36Tree.T120.g975,[11,10,5,3,4,1,7,0,6,8,9,2,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false]] 7 [161,144,144,132,130,128,0] [0,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N056
