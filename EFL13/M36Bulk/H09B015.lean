module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T035
public import EFL13.M36Tree.T037
public import EFL13.M36Tree.T043
public import EFL13.M36Tree.T044
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T051
public import EFL13.M36Tree.T053
public import EFL13.M36Tree.T054
public import EFL13.M36Tree.T056
public import EFL13.M36Tree.T057
@[expose] public section

namespace EFLM36Bulk.D003N094
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g438,[0,8,9,7,6,4,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[2,9,8,0,1,6,7,3,4,5,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[1,9,8,7,0,5,6,4,3,2,10,11,12]⟩,⟨EFLM36Tree.T053.g436,[1,9,8,0,2,5,6,3,4,7,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,false,false,false,true,true,false,false,false]] 9 [70,40,40,36,35,33,0,0,0] [2,1,1,1,0,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N094

namespace EFLM36Bulk.D003N095
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g438,[0,8,9,6,7,4,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[2,8,9,0,1,6,7,4,3,5,10,11,12]⟩,⟨EFLM36Tree.T057.g465,[1,8,9,7,0,5,6,3,4,2,10,11,12]⟩,⟨EFLM36Tree.T053.g436,[1,8,9,0,2,5,6,4,3,7,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,false,false,true,false,true,false,false,false]] 9 [70,40,40,37,34,33,0,0,0] [2,1,1,0,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N095

namespace EFLM36Bulk.D003N096
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T056.g461,[0,8,9,7,1,5,4,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,false,false,true,true,false,false,false,false]] 9 [70,40,40,37,35,32,0,0,0] [2,1,1,0,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N096

namespace EFLM36Bulk.D003N097
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T057.g466,[2,9,8,1,0,6,7,3,4,5,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[2,8,9,1,0,6,7,4,3,5,10,11,12]⟩,⟨EFLM36Tree.T056.g461,[0,8,9,1,7,5,4,2,3,6,10,11,12]⟩,⟨EFLM36Tree.T051.g417,[1,8,9,2,3,5,6,0,4,7,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[1,9,8,2,0,6,5,3,4,7,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[1,8,9,2,0,6,5,4,3,7,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,true,false,false,false,true,false,false,false]] 9 [70,41,40,36,34,33,0,0,0] [2,0,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N097

namespace EFLM36Bulk.D003N098
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T057.g465,[1,8,9,0,7,5,6,3,4,2,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[1,9,8,0,2,5,6,3,4,7,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,true,false,false,true,false,false,false,false]] 9 [70,41,40,36,35,32,0,0,0] [2,0,1,1,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N098

namespace EFLM36Bulk.D003N099
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T057.g465,[1,9,8,0,7,5,6,4,3,2,10,11,12]⟩,⟨EFLM36Tree.T057.g466,[1,8,9,0,2,5,6,4,3,7,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,true,false,true,false,false,false,false,false]] 9 [70,41,40,37,34,32,0,0,0] [2,0,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N099

namespace EFLM36Bulk.D003N100
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g436,[1,9,8,2,0,5,6,3,4,7,10,11,12]⟩,⟨EFLM36Tree.T053.g436,[1,8,9,2,0,5,6,4,3,7,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,true,true,false,false,false,false,false,false]] 9 [70,41,41,36,34,32,0,0,0] [2,0,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N100

namespace EFLM36Bulk.D003N101
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T054.g440,[1,8,9,0,4,7,6,2,3,5,10,11,12]⟩,⟨EFLM36Tree.T054.g440,[1,8,9,0,4,6,7,2,3,5,10,11,12]⟩,⟨EFLM36Tree.T057.g467,[1,8,9,0,3,4,7,2,5,6,10,11,12]⟩,⟨EFLM36Tree.T043.g352,[8,2,0,9,7,1,3,6,4,5,10,11,12]⟩,⟨EFLM36Tree.T043.g352,[8,2,0,9,7,3,1,6,4,5,10,11,12]⟩,⟨EFLM36Tree.T043.g351,[8,2,0,9,7,1,5,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T043.g352,[8,0,2,9,7,1,3,4,6,5,10,11,12]⟩,⟨EFLM36Tree.T043.g352,[8,0,2,9,7,3,1,4,6,5,10,11,12]⟩,⟨EFLM36Tree.T043.g351,[8,0,2,9,7,1,5,4,6,3,10,11,12]⟩,⟨EFLM36Tree.T046.g378,[8,4,2,9,7,3,1,0,6,5,10,11,12]⟩,⟨EFLM36Tree.T037.g307,[8,2,0,9,7,4,1,6,5,3,10,11,12]⟩,⟨EFLM36Tree.T037.g307,[8,0,2,9,7,4,1,5,6,3,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,false,false,false,false,true,false,false,false]] 9 [71,40,40,36,34,33,0,0,0] [1,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N101

namespace EFLM36Bulk.D003N102
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T043.g352,[8,2,0,7,9,1,3,6,4,5,10,11,12]⟩,⟨EFLM36Tree.T043.g352,[8,2,0,7,9,3,1,6,4,5,10,11,12]⟩,⟨EFLM36Tree.T043.g351,[8,2,0,7,9,1,5,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T044.g362,[8,0,1,9,7,2,3,4,5,6,10,11,12]⟩,⟨EFLM36Tree.T057.g464,[6,9,8,0,5,1,2,3,4,7,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,false,false,false,true,false,false,false,false]] 9 [71,40,40,36,35,32,0,0,0] [1,1,1,1,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N102

namespace EFLM36Bulk.D003N103
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T043.g352,[8,0,2,7,9,1,3,4,6,5,10,11,12]⟩,⟨EFLM36Tree.T043.g352,[8,0,2,7,9,3,1,4,6,5,10,11,12]⟩,⟨EFLM36Tree.T043.g351,[8,0,2,7,9,1,5,4,6,3,10,11,12]⟩,⟨EFLM36Tree.T044.g362,[8,0,1,7,9,2,3,4,5,6,10,11,12]⟩,⟨EFLM36Tree.T057.g464,[6,8,9,0,5,1,2,4,3,7,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,false,false,true,false,false,false,false,false]] 9 [71,40,40,37,34,32,0,0,0] [1,1,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N103

namespace EFLM36Bulk.D003N104
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T046.g378,[8,4,2,7,9,3,1,0,6,5,10,11,12]⟩,⟨EFLM36Tree.T037.g307,[8,2,0,7,9,4,1,6,5,3,10,11,12]⟩,⟨EFLM36Tree.T037.g307,[8,0,2,7,9,4,1,5,6,3,10,11,12]⟩,⟨EFLM36Tree.T057.g464,[6,9,8,5,0,1,2,3,4,7,10,11,12]⟩,⟨EFLM36Tree.T057.g464,[6,8,9,5,0,1,2,4,3,7,10,11,12]⟩,⟨EFLM36Tree.T056.g462,[1,8,9,0,4,5,6,2,3,7,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,false,false,false,false,false,false,false]] 9 [71,41,40,36,34,32,0,0,0] [1,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N104

namespace EFLM36Bulk.D003N124
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g287,[6,9,0,7,8,1,2,4,5,3,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,false,false,true,true,true,false,false,false]] 9 [66,40,40,37,35,33,0,0,0] [3,1,1,0,0,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N124
