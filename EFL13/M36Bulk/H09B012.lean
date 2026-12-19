module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T095
public import EFL13.M36Tree.T096
public import EFL13.M36Tree.T097
public import EFL13.M36Tree.T098
public import EFL13.M36Tree.T100
public import EFL13.M36Tree.T101
public import EFL13.M36Tree.T103
public import EFL13.M36Tree.T104
public import EFL13.M36Tree.T105
public import EFL13.M36Tree.T109
public import EFL13.M36Tree.T110
public import EFL13.M36Tree.T111
@[expose] public section

namespace EFLM36Bulk.D002N283
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g786,[10,9,6,8,4,2,3,5,1,0,7,11,12]⟩,⟨EFLM36Tree.T097.g786,[10,9,6,8,4,2,5,3,1,0,7,11,12]⟩,⟨EFLM36Tree.T095.g773,[10,9,6,8,4,2,0,5,1,3,7,11,12]⟩,⟨EFLM36Tree.T097.g787,[10,9,6,8,5,2,3,4,1,0,7,11,12]⟩,⟨EFLM36Tree.T095.g774,[10,9,6,8,5,2,0,4,1,3,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false],[false,false,false,false,true,true,false,false,false]] 9 [40,38,36,36,35,33,32,0,0] [1,0,1,1,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N283

namespace EFLM36Bulk.D002N284
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T105.g853,[10,9,0,8,3,5,4,2,6,1,7,11,12]⟩,⟨EFLM36Tree.T100.g815,[10,9,6,8,3,2,4,5,1,0,7,11,12]⟩,⟨EFLM36Tree.T100.g815,[10,9,8,6,3,4,2,5,0,1,7,11,12]⟩,⟨EFLM36Tree.T101.g817,[10,9,6,8,5,2,4,3,1,0,7,11,12]⟩,⟨EFLM36Tree.T101.g817,[10,9,8,6,5,4,2,3,0,1,7,11,12]⟩,⟨EFLM36Tree.T098.g794,[10,9,6,8,5,2,4,0,1,3,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false],[false,false,true,false,false,true,false,false,false]] 9 [40,38,37,36,34,33,32,0,0] [1,0,0,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N284

namespace EFLM36Bulk.D002N285
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g841,[10,9,7,8,5,3,4,1,2,0,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false],[false,false,true,false,true,false,false,false,false]] 9 [40,38,37,36,35,32,32,0,0] [1,0,0,1,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N285

namespace EFLM36Bulk.D002N286
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g846,[10,9,8,7,5,4,2,3,1,0,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false]] 9 [40,38,37,37,34,32,32,0,0] [1,0,0,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N286

namespace EFLM36Bulk.D002N287
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T105.g854,[10,9,8,0,5,4,2,3,1,6,7,11,12]⟩,⟨EFLM36Tree.T100.g816,[10,9,6,8,4,2,3,5,1,0,7,11,12]⟩,⟨EFLM36Tree.T100.g814,[10,9,8,6,2,4,3,5,0,1,7,11,12]⟩,⟨EFLM36Tree.T100.g816,[10,9,6,8,4,2,5,3,1,0,7,11,12]⟩,⟨EFLM36Tree.T100.g814,[10,9,8,6,2,4,5,3,0,1,7,11,12]⟩,⟨EFLM36Tree.T098.g793,[10,9,6,8,4,2,0,5,1,3,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false],[true,false,false,false,false,true,false,false,false]] 9 [41,38,36,36,34,33,32,0,0] [0,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N287

namespace EFLM36Bulk.D002N288
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T103.g840,[10,9,7,8,4,3,5,1,2,0,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false],[true,false,false,false,true,false,false,false,false]] 9 [41,38,36,36,35,32,32,0,0] [0,0,1,1,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N288

namespace EFLM36Bulk.D002N289
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g844,[10,9,8,7,3,4,2,5,1,0,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false],[true,false,true,false,false,false,false,false,false]] 9 [41,38,37,36,34,32,32,0,0] [0,0,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N289

namespace EFLM36Bulk.D002N302
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T110.g895,[10,8,0,9,6,1,3,4,7,2,5,11,12]⟩,⟨EFLM36Tree.T110.g895,[10,8,0,9,6,3,1,4,7,2,5,11,12]⟩,⟨EFLM36Tree.T110.g890,[10,8,0,9,6,1,5,4,7,2,3,11,12]⟩,⟨EFLM36Tree.T110.g896,[10,8,0,9,3,1,2,4,7,5,6,11,12]⟩,⟨EFLM36Tree.T109.g888,[10,8,0,9,3,1,5,4,7,2,6,11,12]⟩,⟨EFLM36Tree.T111.g898,[10,8,0,9,6,2,1,4,7,5,3,11,12]⟩,⟨EFLM36Tree.T110.g894,[10,8,0,9,5,1,3,4,7,2,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,false,true,false,true,true,false,false]] 9 [40,36,36,35,34,33,33,0,0] [1,1,1,0,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N302

namespace EFLM36Bulk.D002N303
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T096.g783,[10,8,6,9,4,3,0,1,2,5,7,11,12]⟩,⟨EFLM36Tree.T096.g783,[10,8,6,9,4,0,3,1,2,5,7,11,12]⟩,⟨EFLM36Tree.T096.g781,[10,8,6,9,4,0,5,1,2,3,7,11,12]⟩,⟨EFLM36Tree.T095.g771,[10,8,6,9,5,3,4,1,2,0,7,11,12]⟩,⟨EFLM36Tree.T096.g784,[10,8,6,9,5,0,3,1,2,4,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,false,true,true,true,false,false,false]] 9 [40,36,36,35,35,33,32,0,0] [1,1,1,0,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N303

namespace EFLM36Bulk.D002N304
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T110.g890,[10,0,8,9,6,4,7,1,5,2,3,11,12]⟩,⟨EFLM36Tree.T110.g895,[10,0,8,9,6,4,7,3,1,2,5,11,12]⟩,⟨EFLM36Tree.T111.g898,[10,0,8,9,6,4,7,2,1,3,5,11,12]⟩,⟨EFLM36Tree.T110.g894,[10,0,8,9,5,4,7,1,3,2,6,11,12]⟩,⟨EFLM36Tree.T110.g896,[10,0,8,9,3,4,7,1,2,5,6,11,12]⟩,⟨EFLM36Tree.T109.g888,[10,0,8,9,3,4,7,1,5,2,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,true,false,false,false,true,true,false,false]] 9 [40,37,36,34,34,33,33,0,0] [1,0,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N304

namespace EFLM36Bulk.D002N305
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T100.g815,[10,6,8,9,3,2,1,4,0,5,7,11,12]⟩,⟨EFLM36Tree.T100.g815,[10,8,6,9,3,4,0,2,1,5,7,11,12]⟩,⟨EFLM36Tree.T105.g853,[10,0,8,9,3,5,6,4,1,2,7,11,12]⟩,⟨EFLM36Tree.T098.g794,[10,6,8,9,5,2,1,4,3,0,7,11,12]⟩,⟨EFLM36Tree.T101.g817,[10,6,8,9,5,2,1,4,0,3,7,11,12]⟩,⟨EFLM36Tree.T101.g817,[10,8,6,9,5,4,0,2,1,3,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,true,false,true,false,true,false,false,false]] 9 [40,37,36,35,34,33,32,0,0] [1,0,1,0,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N305

namespace EFLM36Bulk.D002N306
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g846,[10,8,7,9,5,4,1,2,3,0,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,true,false,true,true,false,false,false,false]] 9 [40,37,36,35,35,32,32,0,0] [1,0,1,0,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N306
