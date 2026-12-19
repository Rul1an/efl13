module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T095
public import EFL13.M36Tree.T096
public import EFL13.M36Tree.T098
public import EFL13.M36Tree.T099
public import EFL13.M36Tree.T100
public import EFL13.M36Tree.T101
public import EFL13.M36Tree.T102
public import EFL13.M36Tree.T104
public import EFL13.M36Tree.T105
public import EFL13.M36Tree.T107
public import EFL13.M36Tree.T108
public import EFL13.M36Tree.T109
public import EFL13.M36Tree.T110
public import EFL13.M36Tree.T111
@[expose] public section

namespace EFLM36Bulk.D002N206
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T098.g794,[6,8,10,9,2,1,4,3,5,0,7,11,12]⟩,⟨EFLM36Tree.T100.g815,[6,8,10,9,2,1,4,0,3,5,7,11,12]⟩,⟨EFLM36Tree.T101.g817,[6,8,10,9,2,1,4,0,5,3,7,11,12]⟩,⟨EFLM36Tree.T100.g815,[8,6,10,9,4,0,2,1,3,5,7,11,12]⟩,⟨EFLM36Tree.T101.g817,[8,6,10,9,4,0,2,1,5,3,7,11,12]⟩,⟨EFLM36Tree.T105.g853,[0,8,10,9,5,6,4,1,3,2,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,false,true,false,false,true,false,false,false]] 9 [41,40,37,36,34,33,32,0,0] [0,1,0,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N206

namespace EFLM36Bulk.D002N207
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T107.g865,[8,0,10,9,3,2,5,6,4,7,1,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,false,true,false,true,false,false,false,false]] 9 [41,40,37,36,35,32,32,0,0] [0,1,0,1,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N207

namespace EFLM36Bulk.D002N208
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g846,[8,7,10,9,4,1,2,3,5,6,0,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false]] 9 [41,40,37,37,34,32,32,0,0] [0,1,0,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N208

namespace EFLM36Bulk.D002N209
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T095.g771,[6,8,10,9,1,2,3,4,5,0,7,11,12]⟩,⟨EFLM36Tree.T096.g783,[6,8,10,9,1,2,3,0,4,5,7,11,12]⟩,⟨EFLM36Tree.T096.g784,[6,8,10,9,1,2,3,0,5,4,7,11,12]⟩,⟨EFLM36Tree.T096.g783,[6,8,10,9,1,2,0,3,4,5,7,11,12]⟩,⟨EFLM36Tree.T096.g784,[6,8,10,9,1,2,0,3,5,4,7,11,12]⟩,⟨EFLM36Tree.T096.g781,[6,8,10,9,1,2,0,5,4,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,true,false,false,false,true,false,false,false]] 9 [41,41,36,36,34,33,32,0,0] [0,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N209

namespace EFLM36Bulk.D002N210
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g843,[7,8,10,9,2,3,5,1,4,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,true,false,false,true,false,false,false,false]] 9 [41,41,36,36,35,32,32,0,0] [0,0,1,1,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N210

namespace EFLM36Bulk.D002N211
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g846,[7,8,10,9,2,3,4,1,5,6,0,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,true,true,false,false,false,false,false,false]] 9 [41,41,37,36,34,32,32,0,0] [0,0,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N211

namespace EFLM36Bulk.D002N225
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T110.g896,[8,10,0,9,1,2,3,4,7,5,6,11,12]⟩,⟨EFLM36Tree.T110.g895,[8,10,0,9,1,3,6,4,7,5,2,11,12]⟩,⟨EFLM36Tree.T111.g898,[8,10,0,9,1,2,6,4,7,5,3,11,12]⟩,⟨EFLM36Tree.T110.g895,[8,10,0,9,3,1,6,4,7,5,2,11,12]⟩,⟨EFLM36Tree.T110.g894,[8,10,0,9,3,1,5,4,7,2,6,11,12]⟩,⟨EFLM36Tree.T111.g898,[8,10,0,9,2,1,6,4,7,5,3,11,12]⟩,⟨EFLM36Tree.T110.g894,[8,10,0,9,1,3,5,4,7,2,6,11,12]⟩,⟨EFLM36Tree.T110.g890,[8,10,0,9,1,5,6,4,7,2,3,11,12]⟩,⟨EFLM36Tree.T109.g888,[8,10,0,9,1,5,3,4,7,2,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,false,true,false,true,true,false,false]] 9 [40,40,36,35,34,33,33,0,0] [1,1,1,0,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N225

namespace EFLM36Bulk.D002N226
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T095.g771,[8,10,6,9,3,4,5,1,2,0,7,11,12]⟩,⟨EFLM36Tree.T096.g783,[8,10,6,9,3,0,4,1,2,5,7,11,12]⟩,⟨EFLM36Tree.T096.g784,[8,10,6,9,3,0,5,1,2,4,7,11,12]⟩,⟨EFLM36Tree.T096.g783,[8,10,6,9,0,3,4,1,2,5,7,11,12]⟩,⟨EFLM36Tree.T096.g784,[8,10,6,9,0,3,5,1,2,4,7,11,12]⟩,⟨EFLM36Tree.T096.g781,[8,10,6,9,0,5,4,1,2,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,false,true,true,true,false,false,false]] 9 [40,40,36,35,35,33,32,0,0] [1,1,1,0,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N226

namespace EFLM36Bulk.D002N227
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T102.g825,[1,10,8,9,6,7,4,0,5,2,3,11,12]⟩,⟨EFLM36Tree.T102.g826,[8,10,1,9,0,2,4,6,7,5,3,11,12]⟩,⟨EFLM36Tree.T102.g826,[8,10,1,9,2,0,4,6,7,5,3,11,12]⟩,⟨EFLM36Tree.T099.g805,[8,10,1,9,2,3,4,6,7,0,5,11,12]⟩,⟨EFLM36Tree.T102.g825,[8,10,1,9,0,5,4,6,7,2,3,11,12]⟩,⟨EFLM36Tree.T108.g874,[8,10,0,9,1,5,3,4,7,2,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,true,false,false,true,true,false,false]] 9 [40,40,37,34,34,33,33,0,0] [1,1,0,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N227

namespace EFLM36Bulk.D002N228
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T105.g851,[8,10,0,9,2,3,4,5,6,1,7,11,12]⟩,⟨EFLM36Tree.T101.g820,[8,10,6,9,3,0,4,2,1,5,7,11,12]⟩,⟨EFLM36Tree.T105.g855,[8,10,0,9,2,1,4,5,6,3,7,11,12]⟩,⟨EFLM36Tree.T101.g820,[8,10,6,9,0,3,4,2,1,5,7,11,12]⟩,⟨EFLM36Tree.T105.g855,[8,10,0,9,1,2,4,5,6,3,7,11,12]⟩,⟨EFLM36Tree.T099.g806,[8,10,6,9,0,5,4,2,1,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,true,true,false,true,false,false,false]] 9 [40,40,37,35,34,33,32,0,0] [1,1,0,0,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N228

namespace EFLM36Bulk.D002N229
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g843,[8,10,7,9,5,1,4,2,3,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,true,true,true,false,false,false,false]] 9 [40,40,37,35,35,32,32,0,0] [1,1,0,0,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N229

namespace EFLM36Bulk.D002N230
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T110.g890,[0,10,8,9,4,7,6,1,5,3,2,11,12]⟩,⟨EFLM36Tree.T111.g898,[0,10,8,9,4,7,6,2,1,3,5,11,12]⟩,⟨EFLM36Tree.T110.g895,[0,10,8,9,4,7,6,3,1,2,5,11,12]⟩,⟨EFLM36Tree.T110.g894,[0,10,8,9,4,7,5,3,1,2,6,11,12]⟩,⟨EFLM36Tree.T110.g896,[0,10,8,9,4,7,3,1,2,5,6,11,12]⟩,⟨EFLM36Tree.T109.g888,[0,10,8,9,4,7,3,1,5,2,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[true,false,false,false,false,true,true,false,false]] 9 [41,40,36,34,34,33,33,0,0] [0,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N230
