module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T095
public import EFL13.M36Tree.T096
public import EFL13.M36Tree.T097
public import EFL13.M36Tree.T101
public import EFL13.M36Tree.T103
public import EFL13.M36Tree.T106
public import EFL13.M36Tree.T107
public import EFL13.M36Tree.T109
public import EFL13.M36Tree.T110
public import EFL13.M36Tree.T111
@[expose] public section

namespace EFLM36Bulk.D002N253
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T101.g818,[9,10,0,8,4,2,3,5,6,7,1,11,12]⟩,⟨EFLM36Tree.T107.g871,[9,10,1,8,3,2,6,5,0,4,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false]] 9 [41,40,36,35,32,32,32,0,0] [0,1,1,0,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N253

namespace EFLM36Bulk.D002N254
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T101.g818,[9,0,10,8,4,2,5,3,6,7,1,11,12]⟩,⟨EFLM36Tree.T107.g871,[9,1,10,8,3,2,5,6,0,4,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false]] 9 [41,40,37,34,32,32,32,0,0] [0,1,0,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N254

namespace EFLM36Bulk.D002N255
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T106.g864,[8,10,2,9,3,4,5,7,0,1,6,11,12]⟩,⟨EFLM36Tree.T103.g838,[8,10,1,9,3,4,2,7,0,5,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] 9 [41,41,36,34,32,32,32,0,0] [0,0,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N255

namespace EFLM36Bulk.D002N273
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T110.g891,[10,9,0,8,5,3,2,6,4,7,1,11,12]⟩,⟨EFLM36Tree.T110.g891,[10,9,0,8,5,2,6,3,4,7,1,11,12]⟩,⟨EFLM36Tree.T110.g891,[10,9,8,0,5,3,2,6,4,1,7,11,12]⟩,⟨EFLM36Tree.T110.g891,[10,9,8,0,5,2,6,3,4,1,7,11,12]⟩,⟨EFLM36Tree.T110.g892,[10,9,8,0,6,2,3,5,4,1,7,11,12]⟩,⟨EFLM36Tree.T110.g892,[10,9,8,0,6,2,5,3,4,1,7,11,12]⟩,⟨EFLM36Tree.T109.g887,[10,9,8,0,6,2,1,5,4,3,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,true,false,true,false,false]] 9 [40,36,36,36,35,34,33,0,0] [1,1,1,1,0,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N273

namespace EFLM36Bulk.D002N274
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T095.g775,[10,9,6,8,4,3,0,5,1,2,7,11,12]⟩,⟨EFLM36Tree.T095.g775,[10,9,6,8,4,0,5,3,1,2,7,11,12]⟩,⟨EFLM36Tree.T095.g776,[10,9,6,8,5,0,3,4,1,2,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,true,true,false,false,false]] 9 [40,36,36,36,35,35,32,0,0] [1,1,1,1,0,0,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N274

namespace EFLM36Bulk.D002N275
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T110.g896,[10,9,8,0,3,4,5,6,1,2,7,11,12]⟩,⟨EFLM36Tree.T109.g888,[10,9,8,0,3,4,2,6,1,5,7,11,12]⟩,⟨EFLM36Tree.T111.g898,[10,9,8,0,6,4,3,5,2,1,7,11,12]⟩,⟨EFLM36Tree.T111.g898,[10,9,8,0,6,4,5,3,2,1,7,11,12]⟩,⟨EFLM36Tree.T110.g894,[10,9,8,0,5,4,2,6,1,3,7,11,12]⟩,⟨EFLM36Tree.T110.g890,[10,9,8,0,6,4,2,3,1,5,7,11,12]⟩,⟨EFLM36Tree.T110.g895,[10,9,8,0,6,4,2,5,1,3,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,true,false,false,false,false,true,false,false]] 9 [40,37,36,36,34,34,33,0,0] [1,0,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N275

namespace EFLM36Bulk.D002N276
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g786,[10,9,8,6,4,2,3,5,1,0,7,11,12]⟩,⟨EFLM36Tree.T097.g786,[10,9,8,6,4,2,5,3,1,0,7,11,12]⟩,⟨EFLM36Tree.T095.g773,[10,9,8,6,4,2,0,5,1,3,7,11,12]⟩,⟨EFLM36Tree.T097.g787,[10,9,8,6,5,2,3,4,1,0,7,11,12]⟩,⟨EFLM36Tree.T095.g774,[10,9,8,6,5,2,0,4,1,3,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,true,false,false,true,false,false,false,false]] 9 [40,37,36,36,35,34,32,0,0] [1,0,1,1,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N276

namespace EFLM36Bulk.D002N277
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T096.g781,[10,9,8,6,4,1,2,3,0,5,7,11,12]⟩,⟨EFLM36Tree.T096.g783,[10,9,8,6,4,1,2,5,0,3,7,11,12]⟩,⟨EFLM36Tree.T096.g784,[10,9,8,6,5,1,2,4,0,3,7,11,12]⟩,⟨EFLM36Tree.T095.g771,[10,9,8,6,5,1,2,0,3,4,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,true,true,false,false,false,false,false,false]] 9 [40,37,37,36,34,34,32,0,0] [1,0,0,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N277

namespace EFLM36Bulk.D002N278
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T111.g897,[10,9,8,0,4,3,5,6,1,2,7,11,12]⟩,⟨EFLM36Tree.T110.g889,[10,9,8,0,4,3,2,6,1,5,7,11,12]⟩,⟨EFLM36Tree.T111.g897,[10,9,8,0,4,5,3,6,1,2,7,11,12]⟩,⟨EFLM36Tree.T111.g897,[10,9,8,0,4,5,6,3,1,2,7,11,12]⟩,⟨EFLM36Tree.T110.g893,[10,9,8,0,4,5,2,6,1,3,7,11,12]⟩,⟨EFLM36Tree.T110.g889,[10,9,8,0,4,2,6,3,1,5,7,11,12]⟩,⟨EFLM36Tree.T110.g893,[10,9,8,0,4,2,6,5,1,3,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,false,false,false,false,true,false,false]] 9 [41,36,36,36,34,34,33,0,0] [0,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N278

namespace EFLM36Bulk.D002N279
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g785,[10,9,8,6,2,3,4,5,1,0,7,11,12]⟩,⟨EFLM36Tree.T097.g785,[10,9,8,6,2,3,5,4,1,0,7,11,12]⟩,⟨EFLM36Tree.T095.g772,[10,9,8,6,2,4,0,5,1,3,7,11,12]⟩,⟨EFLM36Tree.T097.g785,[10,9,8,6,2,5,3,4,1,0,7,11,12]⟩,⟨EFLM36Tree.T095.g772,[10,9,8,6,2,0,5,4,1,3,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,false,false,true,false,false,false,false]] 9 [41,36,36,36,35,34,32,0,0] [0,1,1,1,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N279

namespace EFLM36Bulk.D002N280
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T096.g780,[10,9,8,6,2,1,3,4,0,5,7,11,12]⟩,⟨EFLM36Tree.T096.g782,[10,9,8,6,2,1,4,5,0,3,7,11,12]⟩,⟨EFLM36Tree.T096.g782,[10,9,8,6,2,1,5,4,0,3,7,11,12]⟩,⟨EFLM36Tree.T095.g770,[10,9,8,6,2,1,0,5,3,4,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,true,false,false,false,false,false,false,false]] 9 [41,37,36,36,34,34,32,0,0] [0,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N280

namespace EFLM36Bulk.D002N282
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T111.g898,[10,9,0,8,6,4,5,3,7,2,1,11,12]⟩,⟨EFLM36Tree.T111.g898,[10,9,0,8,6,4,3,5,7,2,1,11,12]⟩,⟨EFLM36Tree.T110.g894,[10,9,0,8,5,4,2,6,7,1,3,11,12]⟩,⟨EFLM36Tree.T110.g896,[10,9,0,8,3,4,5,6,7,1,2,11,12]⟩,⟨EFLM36Tree.T109.g888,[10,9,0,8,3,4,2,6,7,1,5,11,12]⟩,⟨EFLM36Tree.T110.g895,[10,9,0,8,6,4,2,5,7,1,3,11,12]⟩,⟨EFLM36Tree.T110.g890,[10,9,0,8,6,4,2,3,7,1,5,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false],[false,false,false,false,false,true,true,false,false]] 9 [40,38,36,36,34,33,33,0,0] [1,0,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N282
