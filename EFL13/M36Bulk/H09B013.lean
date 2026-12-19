module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T095
public import EFL13.M36Tree.T096
public import EFL13.M36Tree.T097
public import EFL13.M36Tree.T099
public import EFL13.M36Tree.T101
public import EFL13.M36Tree.T102
public import EFL13.M36Tree.T104
public import EFL13.M36Tree.T105
public import EFL13.M36Tree.T107
public import EFL13.M36Tree.T108
public import EFL13.M36Tree.T109
@[expose] public section

namespace EFLM36Bulk.D002N307
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T096.g783,[10,6,8,9,4,1,2,3,0,5,7,11,12]⟩,⟨EFLM36Tree.T096.g783,[10,6,8,9,4,1,2,0,3,5,7,11,12]⟩,⟨EFLM36Tree.T096.g781,[10,6,8,9,4,1,2,0,5,3,7,11,12]⟩,⟨EFLM36Tree.T095.g771,[10,6,8,9,5,1,2,3,4,0,7,11,12]⟩,⟨EFLM36Tree.T096.g784,[10,6,8,9,5,1,2,0,3,4,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,true,true,false,false,true,false,false,false]] 9 [40,37,37,34,34,33,32,0,0] [1,0,0,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N307

namespace EFLM36Bulk.D002N308
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g846,[10,7,8,9,5,2,3,4,1,0,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,true,true,true,false,false,false,false,false]] 9 [40,37,37,35,34,32,32,0,0] [1,0,0,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N308

namespace EFLM36Bulk.D002N309
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T102.g825,[10,1,8,9,4,6,7,0,5,2,3,11,12]⟩,⟨EFLM36Tree.T102.g826,[10,8,1,9,4,0,2,6,7,5,3,11,12]⟩,⟨EFLM36Tree.T102.g826,[10,8,1,9,4,2,0,6,7,5,3,11,12]⟩,⟨EFLM36Tree.T099.g805,[10,8,1,9,4,2,3,6,7,0,5,11,12]⟩,⟨EFLM36Tree.T102.g825,[10,8,1,9,4,0,5,6,7,2,3,11,12]⟩,⟨EFLM36Tree.T108.g874,[10,8,0,9,3,1,5,4,7,2,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[true,false,false,false,false,true,true,false,false]] 9 [41,36,36,34,34,33,33,0,0] [0,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N309

namespace EFLM36Bulk.D002N310
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T105.g851,[10,8,0,9,4,2,3,5,6,1,7,11,12]⟩,⟨EFLM36Tree.T101.g820,[10,8,6,9,4,3,0,2,1,5,7,11,12]⟩,⟨EFLM36Tree.T105.g855,[10,8,0,9,4,2,1,5,6,3,7,11,12]⟩,⟨EFLM36Tree.T101.g820,[10,8,6,9,4,0,3,2,1,5,7,11,12]⟩,⟨EFLM36Tree.T105.g855,[10,8,0,9,4,1,2,5,6,3,7,11,12]⟩,⟨EFLM36Tree.T099.g806,[10,8,6,9,4,0,5,2,1,3,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[true,false,false,true,false,true,false,false,false]] 9 [41,36,36,35,34,33,32,0,0] [0,1,1,0,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N310

namespace EFLM36Bulk.D002N311
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g843,[10,8,7,9,4,5,1,2,3,0,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[true,false,false,true,true,false,false,false,false]] 9 [41,36,36,35,35,32,32,0,0] [0,1,1,0,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N311

namespace EFLM36Bulk.D002N312
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T101.g820,[10,6,8,9,4,2,1,3,0,5,7,11,12]⟩,⟨EFLM36Tree.T101.g820,[10,6,8,9,4,2,1,0,3,5,7,11,12]⟩,⟨EFLM36Tree.T099.g806,[10,6,8,9,4,2,1,0,5,3,7,11,12]⟩,⟨EFLM36Tree.T105.g851,[10,0,8,9,4,5,6,2,3,1,7,11,12]⟩,⟨EFLM36Tree.T105.g855,[10,0,8,9,4,5,6,1,2,3,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[true,true,false,false,false,true,false,false,false]] 9 [41,37,36,34,34,33,32,0,0] [0,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N312

namespace EFLM36Bulk.D002N313
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T107.g865,[10,8,0,9,4,3,2,5,6,7,1,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[true,true,false,true,false,false,false,false,false]] 9 [41,37,36,35,34,32,32,0,0] [0,0,1,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N313

namespace EFLM36Bulk.D002N314
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g843,[10,7,8,9,4,2,3,5,1,0,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[true,true,true,false,false,false,false,false,false]] 9 [41,37,37,34,34,32,32,0,0] [0,0,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N314

namespace EFLM36Bulk.D002N320
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T109.g881,[3,8,10,9,7,4,1,6,5,2,0,11,12]⟩,⟨EFLM36Tree.T108.g880,[3,8,10,9,7,4,1,5,2,6,0,11,12]⟩,⟨EFLM36Tree.T109.g881,[3,8,10,9,7,1,4,6,5,2,0,11,12]⟩,⟨EFLM36Tree.T109.g885,[10,8,3,9,4,1,2,7,5,6,0,11,12]⟩,⟨EFLM36Tree.T109.g881,[3,9,10,8,7,5,2,6,1,4,0,11,12]⟩,⟨EFLM36Tree.T108.g880,[3,8,10,9,7,1,4,5,2,6,0,11,12]⟩,⟨EFLM36Tree.T109.g881,[3,9,10,8,7,2,5,6,1,4,0,11,12]⟩,⟨EFLM36Tree.T108.g877,[10,8,3,9,4,1,5,7,2,6,0,11,12]⟩,⟨EFLM36Tree.T108.g880,[3,9,10,8,7,2,6,5,1,4,0,11,12]⟩,⟨EFLM36Tree.T096.g778,[10,8,3,9,5,1,2,7,0,4,6,11,12]⟩,⟨EFLM36Tree.T109.g881,[10,8,3,9,6,4,1,7,2,5,0,11,12]⟩,⟨EFLM36Tree.T096.g779,[1,9,10,8,6,4,0,5,2,3,7,11,12]⟩,⟨EFLM36Tree.T109.g881,[10,8,3,9,6,1,4,7,2,5,0,11,12]⟩,⟨EFLM36Tree.T096.g779,[1,9,10,8,6,0,4,5,2,3,7,11,12]⟩,⟨EFLM36Tree.T108.g880,[10,9,3,8,5,2,6,7,1,4,0,11,12]⟩,⟨EFLM36Tree.T096.g777,[10,8,3,9,4,1,2,7,0,5,6,11,12]⟩,⟨EFLM36Tree.T097.g790,[10,8,3,9,4,1,0,7,5,2,6,11,12]⟩,⟨EFLM36Tree.T097.g790,[10,8,3,9,4,0,1,7,5,2,6,11,12]⟩,⟨EFLM36Tree.T096.g777,[10,9,3,8,4,0,5,7,1,2,6,11,12]⟩,⟨EFLM36Tree.T108.g880,[10,8,3,9,5,1,4,7,2,6,0,11,12]⟩,⟨EFLM36Tree.T096.g779,[10,9,1,8,5,0,4,6,2,3,7,11,12]⟩,⟨EFLM36Tree.T109.g881,[10,9,3,8,6,2,5,7,1,4,0,11,12]⟩,⟨EFLM36Tree.T096.g778,[10,9,3,8,5,0,4,7,1,2,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,false,false,false]] 9 [40,36,36,34,33,33,32,0,0] [1,1,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N320

namespace EFLM36Bulk.D002N321
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g788,[10,9,0,8,2,3,4,5,1,6,7,11,12]⟩,⟨EFLM36Tree.T097.g789,[10,9,0,8,4,2,3,5,1,7,6,11,12]⟩,⟨EFLM36Tree.T109.g883,[10,9,1,8,4,3,6,5,2,0,7,11,12]⟩,⟨EFLM36Tree.T097.g789,[10,9,0,8,4,3,2,5,1,7,6,11,12]⟩,⟨EFLM36Tree.T109.g883,[10,9,1,8,4,6,3,5,2,0,7,11,12]⟩,⟨EFLM36Tree.T108.g878,[10,9,1,8,4,2,6,5,3,0,7,11,12]⟩,⟨EFLM36Tree.T109.g884,[10,9,1,8,6,4,3,5,2,0,7,11,12]⟩,⟨EFLM36Tree.T108.g879,[10,9,1,8,6,2,4,5,3,0,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,false,true,true,false,false,false,false]] 9 [40,36,36,35,33,32,32,0,0] [1,1,1,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N321

namespace EFLM36Bulk.D002N322
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g847,[1,9,10,8,6,4,2,3,5,0,7,11,12]⟩,⟨EFLM36Tree.T105.g850,[10,8,1,9,5,4,2,6,3,0,7,11,12]⟩,⟨EFLM36Tree.T099.g804,[2,8,10,9,6,4,3,5,0,1,7,11,12]⟩,⟨EFLM36Tree.T104.g847,[1,8,10,9,6,4,5,3,2,0,7,11,12]⟩,⟨EFLM36Tree.T101.g822,[10,8,2,9,3,4,0,6,5,7,1,11,12]⟩,⟨EFLM36Tree.T099.g804,[2,9,10,8,6,4,0,5,3,1,7,11,12]⟩,⟨EFLM36Tree.T099.g804,[10,8,2,9,5,4,3,6,0,7,1,11,12]⟩,⟨EFLM36Tree.T105.g849,[10,8,2,9,3,4,1,7,5,6,0,11,12]⟩,⟨EFLM36Tree.T099.g804,[10,9,2,8,5,4,0,6,3,1,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false]] 9 [40,37,36,34,33,32,32,0,0] [1,0,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N322

namespace EFLM36Bulk.D002N323
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T101.g818,[10,9,0,8,3,4,2,5,7,6,1,11,12]⟩,⟨EFLM36Tree.T107.g871,[10,9,1,8,6,3,2,5,0,4,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false]] 9 [40,37,36,35,32,32,32,0,0] [1,0,1,0,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N323
