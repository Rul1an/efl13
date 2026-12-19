module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T095
public import EFL13.M36Tree.T097
public import EFL13.M36Tree.T098
public import EFL13.M36Tree.T100
public import EFL13.M36Tree.T101
public import EFL13.M36Tree.T102
public import EFL13.M36Tree.T103
public import EFL13.M36Tree.T104
public import EFL13.M36Tree.T105
public import EFL13.M36Tree.T106
public import EFL13.M36Tree.T107
public import EFL13.M36Tree.T109
public import EFL13.M36Tree.T110
public import EFL13.M36Tree.T111
@[expose] public section

namespace EFLM36Bulk.D002N087
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T110.g896,[9,10,0,8,4,5,6,3,7,1,2,11,12]⟩,⟨EFLM36Tree.T111.g898,[9,10,0,8,4,5,3,6,7,1,2,11,12]⟩,⟨EFLM36Tree.T110.g895,[9,10,0,8,4,5,2,6,7,1,3,11,12]⟩,⟨EFLM36Tree.T111.g898,[9,10,0,8,4,3,5,6,7,1,2,11,12]⟩,⟨EFLM36Tree.T110.g890,[9,10,0,8,4,3,2,6,7,1,5,11,12]⟩,⟨EFLM36Tree.T110.g895,[9,10,0,8,4,2,5,6,7,1,3,11,12]⟩,⟨EFLM36Tree.T110.g890,[9,10,0,8,4,2,3,6,7,1,5,11,12]⟩,⟨EFLM36Tree.T110.g894,[9,10,0,8,4,2,6,5,7,1,3,11,12]⟩,⟨EFLM36Tree.T109.g888,[9,10,0,8,4,2,6,3,7,1,5,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,true,false,false]] 9 [42,40,40,36,34,33,33,0,0] [0,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N087

namespace EFLM36Bulk.D002N088
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g787,[9,10,6,8,2,3,4,5,1,0,7,11,12]⟩,⟨EFLM36Tree.T097.g786,[9,10,6,8,2,3,5,4,1,0,7,11,12]⟩,⟨EFLM36Tree.T095.g774,[9,10,6,8,2,4,0,5,1,3,7,11,12]⟩,⟨EFLM36Tree.T097.g786,[9,10,6,8,2,5,3,4,1,0,7,11,12]⟩,⟨EFLM36Tree.T095.g774,[9,10,6,8,2,0,4,5,1,3,7,11,12]⟩,⟨EFLM36Tree.T095.g773,[9,10,6,8,2,0,5,4,1,3,7,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,false,false,false,true,true,false,false,false]] 9 [42,40,40,36,35,33,32,0,0] [0,1,1,1,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N088

namespace EFLM36Bulk.D002N089
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T105.g854,[9,10,8,0,4,2,3,5,1,6,7,11,12]⟩,⟨EFLM36Tree.T100.g816,[9,10,6,8,2,3,5,4,1,0,7,11,12]⟩,⟨EFLM36Tree.T100.g814,[9,10,8,6,4,3,5,2,0,1,7,11,12]⟩,⟨EFLM36Tree.T100.g816,[9,10,6,8,2,5,3,4,1,0,7,11,12]⟩,⟨EFLM36Tree.T100.g814,[9,10,8,6,4,5,3,2,0,1,7,11,12]⟩,⟨EFLM36Tree.T098.g793,[9,10,6,8,2,0,5,4,1,3,7,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,false,false,true,false,true,false,false,false]] 9 [42,40,40,37,34,33,32,0,0] [0,1,1,0,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N089

namespace EFLM36Bulk.D002N090
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T103.g840,[9,10,7,8,3,5,1,4,2,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,false,false,true,true,false,false,false,false]] 9 [42,40,40,37,35,32,32,0,0] [0,1,1,0,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N090

namespace EFLM36Bulk.D002N091
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T105.g853,[9,10,0,8,5,4,2,3,6,1,7,11,12]⟩,⟨EFLM36Tree.T101.g817,[9,10,6,8,2,4,3,5,1,0,7,11,12]⟩,⟨EFLM36Tree.T101.g817,[9,10,8,6,4,2,3,5,0,1,7,11,12]⟩,⟨EFLM36Tree.T100.g815,[9,10,6,8,2,4,5,3,1,0,7,11,12]⟩,⟨EFLM36Tree.T100.g815,[9,10,8,6,4,2,5,3,0,1,7,11,12]⟩,⟨EFLM36Tree.T098.g794,[9,10,6,8,2,4,0,5,1,3,7,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,true,false,false,false,true,false,false,false]] 9 [42,41,40,36,34,33,32,0,0] [0,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N091

namespace EFLM36Bulk.D002N092
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g841,[9,10,7,8,3,4,1,5,2,6,0,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,true,false,false,true,false,false,false,false]] 9 [42,41,40,36,35,32,32,0,0] [0,0,1,1,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N092

namespace EFLM36Bulk.D002N093
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g844,[9,10,8,7,4,2,5,3,1,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,true,false,true,false,false,false,false,false]] 9 [42,41,40,37,34,32,32,0,0] [0,0,1,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N093

namespace EFLM36Bulk.D002N094
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T104.g846,[9,10,8,7,4,2,3,5,1,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,true,true,false,false,false,false,false,false]] 9 [42,41,41,36,34,32,32,0,0] [0,0,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N094

namespace EFLM36Bulk.D002N143
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T107.g869,[10,0,1,9,6,3,4,7,5,8,2,11,12]⟩,⟨EFLM36Tree.T098.g799,[2,10,9,7,6,8,4,5,3,0,1,11,12]⟩,⟨EFLM36Tree.T107.g869,[10,0,1,9,3,6,4,7,5,8,2,11,12]⟩,⟨EFLM36Tree.T100.g813,[1,10,9,0,6,7,3,4,5,2,8,11,12]⟩,⟨EFLM36Tree.T098.g799,[2,10,9,7,8,6,4,5,3,0,1,11,12]⟩,⟨EFLM36Tree.T100.g813,[1,10,9,0,7,6,3,4,5,2,8,11,12]⟩,⟨EFLM36Tree.T100.g812,[10,1,0,9,2,3,6,7,5,8,4,11,12]⟩,⟨EFLM36Tree.T107.g869,[0,10,9,1,4,7,3,6,5,2,8,11,12]⟩,⟨EFLM36Tree.T107.g869,[0,10,9,1,4,7,6,3,5,2,8,11,12]⟩,⟨EFLM36Tree.T107.g868,[10,0,1,9,2,6,4,7,5,8,3,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,true,false,true,false,false]] 9 [40,40,36,36,35,34,33,0,0] [1,1,1,1,0,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N143

namespace EFLM36Bulk.D002N144
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T102.g827,[1,10,9,8,6,7,0,5,3,4,2,11,12]⟩,⟨EFLM36Tree.T105.g856,[1,10,9,8,6,7,2,5,3,4,0,11,12]⟩,⟨EFLM36Tree.T105.g856,[1,10,9,8,7,6,2,5,3,4,0,11,12]⟩,⟨EFLM36Tree.T102.g827,[10,1,8,9,0,5,6,7,3,4,2,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,true,true,false,false,false]] 9 [40,40,36,36,35,35,32,0,0] [1,1,1,1,0,0,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N144

namespace EFLM36Bulk.D002N145
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T098.g799,[2,9,10,7,6,8,3,0,4,5,1,11,12]⟩,⟨EFLM36Tree.T107.g869,[10,1,0,9,6,3,5,8,4,7,2,11,12]⟩,⟨EFLM36Tree.T098.g799,[2,9,10,7,8,6,3,0,4,5,1,11,12]⟩,⟨EFLM36Tree.T100.g812,[10,0,1,9,2,3,5,8,6,7,4,11,12]⟩,⟨EFLM36Tree.T100.g813,[1,9,10,0,7,6,5,2,3,4,8,11,12]⟩,⟨EFLM36Tree.T107.g869,[10,1,0,9,3,6,5,8,4,7,2,11,12]⟩,⟨EFLM36Tree.T100.g813,[1,9,10,0,6,7,5,2,3,4,8,11,12]⟩,⟨EFLM36Tree.T107.g868,[10,1,0,9,2,6,5,8,4,7,3,11,12]⟩,⟨EFLM36Tree.T107.g869,[0,9,10,1,4,7,5,2,6,3,8,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,true,false,false,false,true,false,false]] 9 [40,40,37,36,34,34,33,0,0] [1,1,0,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N145

namespace EFLM36Bulk.D002N146
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T106.g859,[10,0,7,9,3,4,5,6,2,1,8,11,12]⟩,⟨EFLM36Tree.T100.g810,[10,6,0,9,3,4,2,1,5,8,7,11,12]⟩,⟨EFLM36Tree.T100.g810,[10,0,6,9,3,4,5,8,2,1,7,11,12]⟩,⟨EFLM36Tree.T100.g810,[10,6,0,9,4,3,2,1,5,8,7,11,12]⟩,⟨EFLM36Tree.T100.g810,[10,0,6,9,4,3,5,8,2,1,7,11,12]⟩,⟨EFLM36Tree.T098.g795,[10,7,8,9,0,5,3,1,4,2,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,true,false,true,false,false,false,false]] 9 [40,40,37,36,35,34,32,0,0] [1,1,0,1,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N146
