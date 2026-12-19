module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T096
public import EFL13.M36Tree.T097
public import EFL13.M36Tree.T099
public import EFL13.M36Tree.T101
public import EFL13.M36Tree.T103
public import EFL13.M36Tree.T104
public import EFL13.M36Tree.T105
public import EFL13.M36Tree.T106
public import EFL13.M36Tree.T107
public import EFL13.M36Tree.T108
public import EFL13.M36Tree.T109
@[expose] public section

namespace EFLM36Bulk.D002N324
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T106.g864,[10,8,2,9,5,3,4,7,0,1,6,11,12]⟩,⟨EFLM36Tree.T103.g838,[10,8,1,9,2,3,4,7,0,5,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false]] 9 [40,37,37,34,32,32,32,0,0] [1,0,0,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N324

namespace EFLM36Bulk.D002N325
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g789,[0,9,10,8,5,2,3,4,1,6,7,11,12]⟩,⟨EFLM36Tree.T097.g789,[0,9,10,8,5,3,2,4,1,7,6,11,12]⟩,⟨EFLM36Tree.T109.g884,[1,9,10,8,5,4,3,6,2,0,7,11,12]⟩,⟨EFLM36Tree.T097.g788,[0,9,10,8,5,3,4,2,1,7,6,11,12]⟩,⟨EFLM36Tree.T109.g883,[1,9,10,8,5,3,6,4,2,7,0,11,12]⟩,⟨EFLM36Tree.T108.g879,[1,9,10,8,5,4,2,6,3,0,7,11,12]⟩,⟨EFLM36Tree.T109.g883,[1,9,10,8,5,6,3,4,2,7,0,11,12]⟩,⟨EFLM36Tree.T108.g879,[1,9,10,8,5,2,4,6,3,0,7,11,12]⟩,⟨EFLM36Tree.T108.g878,[1,9,10,8,5,2,6,4,3,0,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,false,true,false,false,false,false]] 9 [41,36,36,34,33,32,32,0,0] [0,1,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N325

namespace EFLM36Bulk.D002N326
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T101.g819,[10,9,0,8,4,2,3,5,6,7,1,11,12]⟩,⟨EFLM36Tree.T107.g870,[10,9,1,8,3,2,6,5,0,4,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false]] 9 [41,36,36,35,32,32,32,0,0] [0,1,1,0,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N326

namespace EFLM36Bulk.D002N327
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T101.g818,[0,9,10,8,5,4,2,3,6,7,1,11,12]⟩,⟨EFLM36Tree.T107.g871,[1,9,10,8,5,3,2,6,0,4,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] 9 [41,37,36,34,32,32,32,0,0] [0,0,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N327

namespace EFLM36Bulk.D002N337
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T109.g885,[10,3,8,9,4,7,1,2,5,6,0,11,12]⟩,⟨EFLM36Tree.T108.g877,[10,3,8,9,4,7,1,5,2,6,0,11,12]⟩,⟨EFLM36Tree.T109.g881,[3,10,8,9,7,6,4,1,2,5,0,11,12]⟩,⟨EFLM36Tree.T109.g881,[3,10,8,9,7,6,1,4,2,5,0,11,12]⟩,⟨EFLM36Tree.T108.g880,[3,10,9,8,7,5,2,6,1,4,0,11,12]⟩,⟨EFLM36Tree.T108.g880,[3,10,8,9,7,5,1,4,2,6,0,11,12]⟩,⟨EFLM36Tree.T109.g881,[3,10,9,8,7,6,2,5,1,4,0,11,12]⟩,⟨EFLM36Tree.T109.g881,[10,3,8,9,6,7,4,1,2,5,0,11,12]⟩,⟨EFLM36Tree.T109.g881,[10,3,8,9,6,7,1,4,2,5,0,11,12]⟩,⟨EFLM36Tree.T108.g880,[10,3,9,8,5,7,2,6,1,4,0,11,12]⟩,⟨EFLM36Tree.T096.g778,[10,3,8,9,5,7,1,2,0,4,6,11,12]⟩,⟨EFLM36Tree.T096.g779,[1,10,9,8,6,5,0,4,2,3,7,11,12]⟩,⟨EFLM36Tree.T108.g880,[10,3,8,9,5,7,1,4,2,6,0,11,12]⟩,⟨EFLM36Tree.T109.g881,[10,3,9,8,6,7,2,5,1,4,0,11,12]⟩,⟨EFLM36Tree.T096.g779,[10,1,9,8,5,6,0,4,2,3,7,11,12]⟩,⟨EFLM36Tree.T096.g778,[10,3,9,8,5,7,0,4,1,2,6,11,12]⟩,⟨EFLM36Tree.T096.g777,[10,3,8,9,4,7,1,2,0,5,6,11,12]⟩,⟨EFLM36Tree.T097.g790,[10,3,8,9,4,7,1,0,5,2,6,11,12]⟩,⟨EFLM36Tree.T097.g790,[10,3,8,9,4,7,0,1,5,2,6,11,12]⟩,⟨EFLM36Tree.T096.g777,[10,3,9,8,4,7,0,5,1,2,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,false,false,false,true,true,false,false,false]] 9 [40,36,34,34,33,33,32,0,0] [1,1,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N337

namespace EFLM36Bulk.D002N338
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g847,[1,10,9,8,6,3,4,2,5,0,7,11,12]⟩,⟨EFLM36Tree.T104.g847,[1,10,8,9,6,3,4,5,2,0,7,11,12]⟩,⟨EFLM36Tree.T101.g822,[10,2,8,9,3,6,4,0,5,7,1,11,12]⟩,⟨EFLM36Tree.T105.g850,[10,1,8,9,5,6,4,2,3,0,7,11,12]⟩,⟨EFLM36Tree.T099.g804,[2,10,8,9,6,5,4,3,0,1,7,11,12]⟩,⟨EFLM36Tree.T099.g804,[2,10,9,8,6,5,4,0,3,1,7,11,12]⟩,⟨EFLM36Tree.T099.g804,[10,2,8,9,5,6,4,3,0,1,7,11,12]⟩,⟨EFLM36Tree.T099.g804,[10,2,9,8,5,6,4,0,3,1,7,11,12]⟩,⟨EFLM36Tree.T105.g849,[10,2,8,9,3,7,4,1,5,6,0,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,false,true,false,true,false,false,false,false]] 9 [40,36,35,34,33,32,32,0,0] [1,1,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N338

namespace EFLM36Bulk.D002N339
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T106.g864,[10,2,8,9,5,7,3,4,0,1,6,11,12]⟩,⟨EFLM36Tree.T103.g838,[10,1,8,9,2,7,3,4,0,5,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false]] 9 [40,36,35,35,32,32,32,0,0] [1,1,0,0,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N339

namespace EFLM36Bulk.D002N340
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g788,[10,0,9,8,2,5,3,4,1,6,7,11,12]⟩,⟨EFLM36Tree.T097.g789,[10,0,9,8,4,5,2,3,1,7,6,11,12]⟩,⟨EFLM36Tree.T109.g883,[10,1,9,8,4,5,3,6,2,0,7,11,12]⟩,⟨EFLM36Tree.T097.g789,[10,0,9,8,4,5,3,2,1,7,6,11,12]⟩,⟨EFLM36Tree.T109.g883,[10,1,9,8,4,5,6,3,2,0,7,11,12]⟩,⟨EFLM36Tree.T108.g878,[10,1,9,8,4,5,2,6,3,0,7,11,12]⟩,⟨EFLM36Tree.T109.g884,[10,1,9,8,6,5,4,3,2,0,7,11,12]⟩,⟨EFLM36Tree.T108.g879,[10,1,9,8,6,5,2,4,3,0,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false]] 9 [40,37,34,34,33,32,32,0,0] [1,0,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N340

namespace EFLM36Bulk.D002N341
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T101.g818,[10,0,9,8,3,5,4,2,7,6,1,11,12]⟩,⟨EFLM36Tree.T107.g871,[10,1,9,8,6,5,3,2,0,4,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false]] 9 [40,37,35,34,32,32,32,0,0] [1,0,0,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N341

namespace EFLM36Bulk.D002N342
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g788,[0,10,9,8,5,2,3,4,1,6,7,11,12]⟩,⟨EFLM36Tree.T097.g789,[0,10,9,8,5,4,2,3,1,7,6,11,12]⟩,⟨EFLM36Tree.T109.g883,[1,10,9,8,5,4,3,6,2,0,7,11,12]⟩,⟨EFLM36Tree.T097.g789,[0,10,9,8,5,4,3,2,1,7,6,11,12]⟩,⟨EFLM36Tree.T109.g883,[1,10,9,8,5,4,6,3,2,0,7,11,12]⟩,⟨EFLM36Tree.T108.g878,[1,10,9,8,5,4,2,6,3,0,7,11,12]⟩,⟨EFLM36Tree.T109.g884,[1,10,9,8,5,6,4,3,2,0,7,11,12]⟩,⟨EFLM36Tree.T108.g879,[1,10,9,8,5,6,2,4,3,0,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[true,false,false,false,true,false,false,false,false]] 9 [41,36,34,34,33,32,32,0,0] [0,1,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N342

namespace EFLM36Bulk.D002N343
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T101.g818,[0,10,9,8,5,3,4,2,7,6,1,11,12]⟩,⟨EFLM36Tree.T107.g871,[1,10,9,8,5,6,3,2,0,4,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false]] 9 [41,36,35,34,32,32,32,0,0] [0,1,0,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N343

namespace EFLM36Bulk.D002N344
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T101.g819,[10,0,9,8,4,5,2,3,6,7,1,11,12]⟩,⟨EFLM36Tree.T107.g870,[10,1,9,8,3,5,2,6,0,4,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] 9 [41,37,34,34,32,32,32,0,0] [0,0,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N344
