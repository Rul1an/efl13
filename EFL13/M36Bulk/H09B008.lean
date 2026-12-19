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
public import EFL13.M36Tree.T106
public import EFL13.M36Tree.T108
public import EFL13.M36Tree.T109
public import EFL13.M36Tree.T110
public import EFL13.M36Tree.T111
@[expose] public section

namespace EFLM36Bulk.D002N182
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T100.g810,[6,9,10,0,2,1,5,3,4,8,7,11,12]⟩,⟨EFLM36Tree.T100.g810,[6,9,10,0,2,1,5,4,3,8,7,11,12]⟩,⟨EFLM36Tree.T098.g795,[7,9,10,8,3,1,4,0,5,2,6,11,12]⟩,⟨EFLM36Tree.T106.g859,[0,9,10,7,5,6,2,3,4,1,8,11,12]⟩,⟨EFLM36Tree.T100.g810,[0,9,10,6,5,8,2,4,3,1,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false],[false,false,true,false,false,true,false,false,false]] 9 [44,40,37,34,34,33,32,0,0] [0,1,0,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N182

namespace EFLM36Bulk.D002N183
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T106.g857,[0,9,10,8,5,6,3,4,2,1,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false],[false,false,true,true,false,false,false,false,false]] 9 [44,40,37,35,34,32,32,0,0] [0,1,0,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N183

namespace EFLM36Bulk.D002N184
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T106.g860,[0,9,10,1,5,6,3,4,2,7,8,11,12]⟩,⟨EFLM36Tree.T106.g860,[0,9,10,1,5,6,3,2,4,7,8,11,12]⟩,⟨EFLM36Tree.T098.g796,[7,9,10,6,3,1,4,0,5,2,8,11,12]⟩,⟨EFLM36Tree.T106.g861,[0,9,10,1,5,6,2,3,4,7,8,11,12]⟩,⟨EFLM36Tree.T098.g798,[7,9,10,6,3,1,0,5,4,2,8,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false],[false,true,false,false,false,true,false,false,false]] 9 [44,41,36,34,34,33,32,0,0] [0,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N184

namespace EFLM36Bulk.D002N185
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T099.g807,[6,9,10,7,2,1,4,3,5,8,0,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false],[false,true,false,true,false,false,false,false,false]] 9 [44,41,36,35,34,32,32,0,0] [0,0,1,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N185

namespace EFLM36Bulk.D002N186
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T099.g808,[6,9,10,7,2,1,3,5,4,0,8,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false],[false,true,true,false,false,false,false,false,false]] 9 [44,41,37,34,34,32,32,0,0] [0,0,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N186

namespace EFLM36Bulk.D002N199
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T102.g825,[1,8,10,9,6,7,0,5,4,2,3,11,12]⟩,⟨EFLM36Tree.T102.g826,[8,1,10,9,0,2,6,7,4,5,3,11,12]⟩,⟨EFLM36Tree.T102.g826,[8,1,10,9,2,0,6,7,4,5,3,11,12]⟩,⟨EFLM36Tree.T099.g805,[8,1,10,9,2,3,6,7,4,0,5,11,12]⟩,⟨EFLM36Tree.T102.g825,[8,1,10,9,0,5,6,7,4,2,3,11,12]⟩,⟨EFLM36Tree.T108.g874,[8,0,10,9,1,5,4,7,3,2,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[false,false,false,false,true,true,true,false,false]] 9 [40,40,36,36,35,33,33,0,0] [1,1,1,1,0,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N199

namespace EFLM36Bulk.D002N200
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T110.g896,[8,0,10,9,1,2,4,7,3,5,6,11,12]⟩,⟨EFLM36Tree.T111.g898,[8,0,10,9,1,2,4,7,6,5,3,11,12]⟩,⟨EFLM36Tree.T110.g895,[8,0,10,9,1,3,4,7,6,5,2,11,12]⟩,⟨EFLM36Tree.T111.g898,[8,0,10,9,2,1,4,7,6,5,3,11,12]⟩,⟨EFLM36Tree.T110.g894,[8,0,10,9,1,3,4,7,5,2,6,11,12]⟩,⟨EFLM36Tree.T110.g895,[8,0,10,9,3,1,4,7,6,5,2,11,12]⟩,⟨EFLM36Tree.T110.g894,[8,0,10,9,3,1,4,7,5,2,6,11,12]⟩,⟨EFLM36Tree.T110.g890,[8,0,10,9,1,5,4,7,6,3,2,11,12]⟩,⟨EFLM36Tree.T109.g888,[8,0,10,9,1,5,4,7,3,2,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[false,false,true,false,false,true,true,false,false]] 9 [40,40,37,36,34,33,33,0,0] [1,1,0,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N200

namespace EFLM36Bulk.D002N201
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T105.g851,[8,0,10,9,2,3,5,6,4,1,7,11,12]⟩,⟨EFLM36Tree.T101.g820,[8,6,10,9,3,0,2,1,4,5,7,11,12]⟩,⟨EFLM36Tree.T105.g855,[8,0,10,9,2,1,5,6,4,3,7,11,12]⟩,⟨EFLM36Tree.T101.g820,[8,6,10,9,0,3,2,1,4,5,7,11,12]⟩,⟨EFLM36Tree.T105.g855,[8,0,10,9,1,2,5,6,4,3,7,11,12]⟩,⟨EFLM36Tree.T099.g806,[8,6,10,9,0,5,2,1,4,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[false,false,true,false,true,true,false,false,false]] 9 [40,40,37,36,35,33,32,0,0] [1,1,0,1,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N201

namespace EFLM36Bulk.D002N202
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T095.g771,[8,6,10,9,3,4,1,2,5,0,7,11,12]⟩,⟨EFLM36Tree.T096.g783,[8,6,10,9,3,0,1,2,4,5,7,11,12]⟩,⟨EFLM36Tree.T096.g784,[8,6,10,9,3,0,1,2,5,4,7,11,12]⟩,⟨EFLM36Tree.T096.g783,[8,6,10,9,0,3,1,2,4,5,7,11,12]⟩,⟨EFLM36Tree.T096.g784,[8,6,10,9,0,3,1,2,5,4,7,11,12]⟩,⟨EFLM36Tree.T096.g781,[8,6,10,9,0,5,1,2,4,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[false,false,true,true,false,true,false,false,false]] 9 [40,40,37,37,34,33,32,0,0] [1,1,0,0,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N202

namespace EFLM36Bulk.D002N203
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g843,[8,7,10,9,5,1,2,3,4,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false]] 9 [40,40,37,37,35,32,32,0,0] [1,1,0,0,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N203

namespace EFLM36Bulk.D002N204
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T111.g898,[0,8,10,9,4,7,1,2,6,3,5,11,12]⟩,⟨EFLM36Tree.T111.g898,[0,8,10,9,4,7,2,1,6,3,5,11,12]⟩,⟨EFLM36Tree.T110.g890,[0,8,10,9,4,7,1,5,6,3,2,11,12]⟩,⟨EFLM36Tree.T110.g896,[0,8,10,9,4,7,1,2,3,5,6,11,12]⟩,⟨EFLM36Tree.T109.g888,[0,8,10,9,4,7,1,5,3,2,6,11,12]⟩,⟨EFLM36Tree.T110.g895,[0,8,10,9,4,7,3,1,6,5,2,11,12]⟩,⟨EFLM36Tree.T110.g894,[0,8,10,9,4,7,3,1,5,2,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,false,false,false,false,true,true,false,false]] 9 [41,40,36,36,34,33,33,0,0] [0,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N204

namespace EFLM36Bulk.D002N205
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T101.g820,[6,8,10,9,2,1,3,0,4,5,7,11,12]⟩,⟨EFLM36Tree.T101.g820,[6,8,10,9,2,1,0,3,4,5,7,11,12]⟩,⟨EFLM36Tree.T099.g806,[6,8,10,9,2,1,0,5,4,3,7,11,12]⟩,⟨EFLM36Tree.T105.g851,[0,8,10,9,5,6,2,3,4,1,7,11,12]⟩,⟨EFLM36Tree.T105.g855,[0,8,10,9,5,6,1,2,4,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,false,false,false,true,true,false,false,false]] 9 [41,40,36,36,35,33,32,0,0] [0,1,1,1,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N205
