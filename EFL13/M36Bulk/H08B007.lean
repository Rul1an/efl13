module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T112
public import EFL13.M36Tree.T118
public import EFL13.M36Tree.T120
public import EFL13.M36Tree.T137
public import EFL13.M36Tree.T138
@[expose] public section

namespace EFLM36Bulk.D007N016
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g909,[11,10,5,6,7,2,3,4,0,1,8,9,12]⟩,⟨EFLM36Tree.T112.g909,[11,10,5,6,7,3,2,4,0,1,9,8,12]⟩,⟨EFLM36Tree.T118.g959,[11,10,4,5,7,3,6,8,1,2,9,0,12]⟩,⟨EFLM36Tree.T112.g909,[11,10,5,6,7,3,4,2,0,1,9,8,12]⟩,⟨EFLM36Tree.T118.g959,[11,10,4,5,7,3,8,6,1,2,9,0,12]⟩,⟨EFLM36Tree.T118.g958,[11,10,4,5,7,6,2,8,1,3,0,9,12]⟩,⟨EFLM36Tree.T118.g959,[11,10,4,5,7,8,3,6,1,2,9,0,12]⟩,⟨EFLM36Tree.T118.g958,[11,10,4,5,7,2,8,6,1,3,0,9,12]⟩]
theorem done : Node [[false,true,true,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false]] 8 [80,80,80,73,72,64,64,0] [1,1,1,0,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N016

namespace EFLM36Bulk.D007N017
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g906,[11,10,5,6,0,7,2,4,3,1,8,9,12]⟩,⟨EFLM36Tree.T112.g906,[11,10,5,6,0,7,2,4,1,3,8,9,12]⟩,⟨EFLM36Tree.T118.g957,[11,10,4,5,2,8,3,6,1,7,9,0,12]⟩,⟨EFLM36Tree.T112.g907,[11,10,5,6,0,7,3,4,1,2,9,8,12]⟩,⟨EFLM36Tree.T118.g958,[11,10,4,5,2,8,6,7,1,3,0,9,12]⟩,⟨EFLM36Tree.T118.g958,[11,10,4,5,2,8,7,6,1,3,0,9,12]⟩,⟨EFLM36Tree.T118.g956,[11,10,4,5,1,7,2,8,3,6,9,0,12]⟩]
theorem done : Node [[false,true,true,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,80,80,72,72,64,64,0] [0,1,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N017

namespace EFLM36Bulk.D007N024
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T120.g972,[11,10,2,4,5,3,7,1,0,6,8,9,12]⟩,⟨EFLM36Tree.T120.g972,[11,10,2,4,5,7,3,1,0,6,8,9,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,3,4,5,6,7,0,1,2,8,9,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,3,4,5,1,7,2,0,6,8,9,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,3,4,5,1,7,0,6,2,8,9,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[false,false,false,false,false,false,true,false]] 8 [80,80,72,72,72,68,67,0] [1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N024

namespace EFLM36Bulk.D007N025
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T120.g972,[11,10,2,4,3,5,7,1,0,6,8,9,12]⟩,⟨EFLM36Tree.T120.g972,[11,10,2,4,3,7,5,1,0,6,8,9,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,4,3,5,6,7,0,1,2,9,8,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,4,3,5,1,7,2,0,6,9,8,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,4,3,5,1,7,0,6,2,9,8,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[false,false,false,false,false,true,false,false]] 8 [80,80,72,72,72,69,66,0] [1,1,1,1,1,0,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N025

namespace EFLM36Bulk.D007N026
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T120.g972,[11,10,2,4,7,5,3,1,0,6,8,9,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,3,4,6,5,7,0,1,2,8,9,12]⟩,⟨EFLM36Tree.T120.g972,[11,10,2,4,7,3,5,1,0,6,8,9,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,4,3,6,5,7,0,1,2,9,8,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,3,4,6,7,5,0,1,2,8,9,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,4,3,6,7,5,0,1,2,9,8,12]⟩,⟨EFLM36Tree.T138.g1114,[11,10,4,5,6,7,8,1,2,3,9,0,12]⟩,⟨EFLM36Tree.T120.g970,[11,10,3,5,6,1,7,0,4,2,8,9,12]⟩,⟨EFLM36Tree.T120.g970,[11,10,3,5,6,1,7,0,2,4,8,9,12]⟩,⟨EFLM36Tree.T137.g1112,[11,10,4,5,7,3,8,2,1,6,9,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[false,false,true,false,false,false,false,false]] 8 [80,80,73,72,72,68,66,0] [1,1,0,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N026

namespace EFLM36Bulk.D007N027
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T120.g969,[11,10,3,4,1,7,5,2,0,6,8,9,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,3,4,1,7,5,0,6,2,8,9,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,4,3,1,7,5,2,0,6,9,8,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,4,3,1,7,5,0,6,2,9,8,12]⟩,⟨EFLM36Tree.T120.g970,[11,10,3,5,1,7,6,0,4,2,8,9,12]⟩,⟨EFLM36Tree.T120.g970,[11,10,3,5,1,7,6,0,2,4,8,9,12]⟩,⟨EFLM36Tree.T137.g1112,[11,10,4,5,3,8,7,2,1,6,9,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[true,false,false,false,false,false,false,false]] 8 [81,80,72,72,72,68,66,0] [0,1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N027

namespace EFLM36Bulk.D007N030
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T120.g972,[11,10,2,7,4,5,3,1,0,6,8,9,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,3,6,4,5,7,0,1,2,8,9,12]⟩,⟨EFLM36Tree.T120.g972,[11,10,2,7,4,3,5,1,0,6,8,9,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,4,6,3,5,7,0,1,2,9,8,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,3,6,4,7,5,0,1,2,8,9,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,4,6,3,7,5,0,1,2,9,8,12]⟩,⟨EFLM36Tree.T138.g1114,[11,10,4,6,5,7,8,1,2,3,9,0,12]⟩,⟨EFLM36Tree.T120.g970,[11,10,3,6,5,1,7,0,4,2,8,9,12]⟩,⟨EFLM36Tree.T120.g970,[11,10,3,6,5,1,7,0,2,4,8,9,12]⟩,⟨EFLM36Tree.T137.g1112,[11,10,4,7,5,3,8,2,1,6,9,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false,false],[false,false,false,false,false,false,true,false]] 8 [80,80,74,72,72,68,65,0] [1,1,0,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N030

namespace EFLM36Bulk.D007N031
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T120.g972,[11,10,2,7,3,4,5,1,0,6,8,9,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,4,6,5,3,7,0,1,2,9,8,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,4,6,5,7,3,0,1,2,9,8,12]⟩,⟨EFLM36Tree.T120.g971,[11,10,4,6,5,1,7,0,2,3,9,8,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false]] 8 [80,80,74,72,72,69,64,0] [1,1,0,1,1,0,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N031

namespace EFLM36Bulk.D007N032
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T120.g973,[11,10,3,6,7,4,5,0,1,2,8,9,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,4,6,7,3,5,0,1,2,9,8,12]⟩,⟨EFLM36Tree.T138.g1114,[11,10,4,6,7,5,8,1,2,3,9,0,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,4,6,7,5,3,0,1,2,9,8,12]⟩,⟨EFLM36Tree.T138.g1114,[11,10,4,6,7,8,5,1,2,3,9,0,12]⟩,⟨EFLM36Tree.T138.g1113,[11,10,5,6,7,3,8,1,2,4,0,9,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false,false],[false,false,false,true,false,false,false,false]] 8 [80,80,74,73,72,68,64,0] [1,1,0,0,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N032

namespace EFLM36Bulk.D007N033
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T120.g970,[11,10,3,6,1,7,5,0,4,2,8,9,12]⟩,⟨EFLM36Tree.T120.g970,[11,10,3,6,1,7,5,0,2,4,8,9,12]⟩,⟨EFLM36Tree.T137.g1112,[11,10,4,7,3,8,5,2,1,6,9,0,12]⟩,⟨EFLM36Tree.T120.g971,[11,10,4,6,1,7,5,0,2,3,9,8,12]⟩,⟨EFLM36Tree.T138.g1113,[11,10,5,6,3,8,7,1,2,4,0,9,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,80,74,72,72,68,64,0] [0,1,0,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N033

namespace EFLM36Bulk.D007N037
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T120.g972,[11,10,7,2,4,5,3,1,0,6,8,9,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,6,3,4,5,7,0,1,2,8,9,12]⟩,⟨EFLM36Tree.T120.g972,[11,10,7,2,4,3,5,1,0,6,8,9,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,6,4,3,5,7,0,1,2,9,8,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,6,3,4,7,5,0,1,2,8,9,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,6,4,3,7,5,0,1,2,9,8,12]⟩,⟨EFLM36Tree.T138.g1114,[11,10,6,4,5,7,8,1,2,3,9,0,12]⟩,⟨EFLM36Tree.T120.g970,[11,10,6,3,5,1,7,0,4,2,8,9,12]⟩,⟨EFLM36Tree.T120.g970,[11,10,6,3,5,1,7,0,2,4,8,9,12]⟩,⟨EFLM36Tree.T137.g1112,[11,10,7,4,5,3,8,2,1,6,9,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,true,false]] 8 [80,80,76,72,72,66,65,0] [1,1,0,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N037

namespace EFLM36Bulk.D007N038
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T120.g972,[11,10,7,2,3,4,5,1,0,6,8,9,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,6,4,5,3,7,0,1,2,9,8,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,6,4,5,7,3,0,1,2,9,8,12]⟩,⟨EFLM36Tree.T120.g971,[11,10,6,4,5,1,7,0,2,3,9,8,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false,false]] 8 [80,80,76,72,72,67,64,0] [1,1,0,1,1,0,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N038
