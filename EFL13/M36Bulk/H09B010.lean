module
public import EFL13.M36Bulk.H08B005
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T095
public import EFL13.M36Tree.T096
public import EFL13.M36Tree.T097
public import EFL13.M36Tree.T098
public import EFL13.M36Tree.T099
public import EFL13.M36Tree.T100
public import EFL13.M36Tree.T101
public import EFL13.M36Tree.T104
public import EFL13.M36Tree.T105
public import EFL13.M36Tree.T107
public import EFL13.M36Tree.T108
public import EFL13.M36Tree.T109
@[expose] public section

namespace EFLM36Bulk.D002N231
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T100.g815,[6,10,8,9,2,1,3,4,0,5,7,11,12]⟩,⟨EFLM36Tree.T098.g794,[6,10,8,9,2,1,5,4,3,0,7,11,12]⟩,⟨EFLM36Tree.T101.g817,[6,10,8,9,2,1,5,4,0,3,7,11,12]⟩,⟨EFLM36Tree.T100.g815,[8,10,6,9,4,0,3,2,1,5,7,11,12]⟩,⟨EFLM36Tree.T105.g853,[0,10,8,9,5,6,3,4,1,2,7,11,12]⟩,⟨EFLM36Tree.T101.g817,[8,10,6,9,4,0,5,2,1,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[true,false,false,true,false,true,false,false,false]] 9 [41,40,36,35,34,33,32,0,0] [0,1,1,0,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N231

namespace EFLM36Bulk.D002N232
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g846,[8,10,7,9,4,1,5,2,3,6,0,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[true,false,false,true,true,false,false,false,false]] 9 [41,40,36,35,35,32,32,0,0] [0,1,1,0,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N232

namespace EFLM36Bulk.D002N233
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T101.g820,[6,10,8,9,2,1,4,3,0,5,7,11,12]⟩,⟨EFLM36Tree.T101.g820,[6,10,8,9,2,1,4,0,3,5,7,11,12]⟩,⟨EFLM36Tree.T099.g806,[6,10,8,9,2,1,4,0,5,3,7,11,12]⟩,⟨EFLM36Tree.T105.g851,[0,10,8,9,5,6,4,2,3,1,7,11,12]⟩,⟨EFLM36Tree.T105.g855,[0,10,8,9,5,6,4,1,2,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[true,false,true,false,false,true,false,false,false]] 9 [41,40,37,34,34,33,32,0,0] [0,1,0,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N233

namespace EFLM36Bulk.D002N234
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T107.g865,[8,10,0,9,3,2,4,5,6,7,1,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[true,false,true,true,false,false,false,false,false]] 9 [41,40,37,35,34,32,32,0,0] [0,1,0,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N234

namespace EFLM36Bulk.D002N235
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T096.g783,[6,10,8,9,1,2,4,3,0,5,7,11,12]⟩,⟨EFLM36Tree.T096.g783,[6,10,8,9,1,2,4,0,3,5,7,11,12]⟩,⟨EFLM36Tree.T096.g781,[6,10,8,9,1,2,4,0,5,3,7,11,12]⟩,⟨EFLM36Tree.T095.g771,[6,10,8,9,1,2,5,3,4,0,7,11,12]⟩,⟨EFLM36Tree.T096.g784,[6,10,8,9,1,2,5,0,3,4,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[true,true,false,false,false,true,false,false,false]] 9 [41,41,36,34,34,33,32,0,0] [0,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N235

namespace EFLM36Bulk.D002N236
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g846,[7,10,8,9,2,3,5,4,1,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[true,true,false,true,false,false,false,false,false]] 9 [41,41,36,35,34,32,32,0,0] [0,0,1,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N236

namespace EFLM36Bulk.D002N237
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g843,[7,10,8,9,2,3,4,5,1,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[true,true,true,false,false,false,false,false,false]] 9 [41,41,37,34,34,32,32,0,0] [0,0,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N237

namespace EFLM36Bulk.D002N243
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,false,false,false]] 9 [40,40,36,34,33,33,32,0,0] [1,1,1,1,1,1,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false],[false,false,true,false,false,false,false,false],[false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N244.done,EFLM36Bulk.D002N245.done,EFLM36Bulk.D002N246.done,EFLM36Bulk.D002N247.done,EFLM36Bulk.D002N248.done,True.intro⟩
end EFLM36Bulk.D002N243

namespace EFLM36Bulk.D002N249
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g789,[9,10,0,8,2,3,4,5,1,6,7,11,12]⟩,⟨EFLM36Tree.T097.g789,[9,10,0,8,3,2,4,5,1,7,6,11,12]⟩,⟨EFLM36Tree.T109.g884,[9,10,1,8,4,3,6,5,2,0,7,11,12]⟩,⟨EFLM36Tree.T097.g788,[9,10,0,8,3,4,2,5,1,7,6,11,12]⟩,⟨EFLM36Tree.T109.g883,[9,10,1,8,3,6,4,5,2,7,0,11,12]⟩,⟨EFLM36Tree.T108.g879,[9,10,1,8,4,2,6,5,3,0,7,11,12]⟩,⟨EFLM36Tree.T109.g883,[9,10,1,8,6,3,4,5,2,7,0,11,12]⟩,⟨EFLM36Tree.T108.g879,[9,10,1,8,2,4,6,5,3,0,7,11,12]⟩,⟨EFLM36Tree.T108.g878,[9,10,1,8,2,6,4,5,3,0,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,false,true,true,false,false,false,false]] 9 [40,40,36,35,33,32,32,0,0] [1,1,1,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N249

namespace EFLM36Bulk.D002N250
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g789,[9,0,10,8,2,3,5,4,1,6,7,11,12]⟩,⟨EFLM36Tree.T097.g789,[9,0,10,8,3,2,5,4,1,7,6,11,12]⟩,⟨EFLM36Tree.T109.g884,[9,1,10,8,4,3,5,6,2,0,7,11,12]⟩,⟨EFLM36Tree.T097.g788,[9,0,10,8,3,4,5,2,1,7,6,11,12]⟩,⟨EFLM36Tree.T109.g883,[9,1,10,8,3,6,5,4,2,7,0,11,12]⟩,⟨EFLM36Tree.T108.g879,[9,1,10,8,4,2,5,6,3,0,7,11,12]⟩,⟨EFLM36Tree.T109.g883,[9,1,10,8,6,3,5,4,2,7,0,11,12]⟩,⟨EFLM36Tree.T108.g879,[9,1,10,8,2,4,5,6,3,0,7,11,12]⟩,⟨EFLM36Tree.T108.g878,[9,1,10,8,2,6,5,4,3,0,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,true,false,true,false,false,false,false]] 9 [40,40,37,34,33,32,32,0,0] [1,1,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N250

namespace EFLM36Bulk.D002N251
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T101.g819,[9,10,0,8,2,3,4,5,6,7,1,11,12]⟩,⟨EFLM36Tree.T107.g870,[9,10,1,8,2,6,3,5,0,4,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false]] 9 [40,40,37,35,32,32,32,0,0] [1,1,0,0,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N251

namespace EFLM36Bulk.D002N252
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T105.g850,[8,10,1,9,4,2,5,6,3,7,0,11,12]⟩,⟨EFLM36Tree.T104.g847,[8,10,1,9,4,5,3,6,2,0,7,11,12]⟩,⟨EFLM36Tree.T099.g804,[8,2,10,9,4,3,6,5,0,7,1,11,12]⟩,⟨EFLM36Tree.T104.g847,[8,1,10,9,4,5,6,3,2,0,7,11,12]⟩,⟨EFLM36Tree.T099.g804,[8,10,2,9,4,3,5,6,0,7,1,11,12]⟩,⟨EFLM36Tree.T105.g849,[8,10,2,9,4,1,3,7,5,6,0,11,12]⟩,⟨EFLM36Tree.T101.g822,[8,10,2,9,4,0,3,6,5,7,1,11,12]⟩,⟨EFLM36Tree.T099.g804,[9,2,10,8,4,0,6,5,3,1,7,11,12]⟩,⟨EFLM36Tree.T099.g804,[9,10,2,8,4,0,5,6,3,1,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,false,true,false,false,false,false]] 9 [41,40,36,34,33,32,32,0,0] [0,1,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N252
