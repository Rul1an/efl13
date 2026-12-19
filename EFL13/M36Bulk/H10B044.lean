module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T012
public import EFL13.M36Tree.T013
public import EFL13.M36Tree.T015
public import EFL13.M36Tree.T016
public import EFL13.M36Tree.T017
@[expose] public section

namespace EFLM36Bulk.D004N041
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T015.g130,[1,7,6,8,5,0,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[1,7,6,8,0,5,4,3,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false]] 10 [37,34,34,21,18,17,0,0,0,0] [2,3,3,0,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N041

namespace EFLM36Bulk.D004N042
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T015.g126,[1,7,6,8,0,3,4,2,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false]] 10 [37,34,34,21,19,16,0,0,0,0] [2,3,3,0,0,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N042

namespace EFLM36Bulk.D004N043
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T017.g149,[6,0,1,8,7,5,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g149,[6,0,8,1,5,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g148,[6,0,1,8,7,5,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g111,[8,0,6,2,4,7,1,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g143,[0,6,5,7,8,1,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T017.g149,[1,7,6,8,0,5,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T015.g126,[7,1,0,3,8,6,2,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[7,2,4,0,8,6,3,5,1,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[7,1,5,0,8,6,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[2,7,6,8,1,0,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[2,7,6,8,1,0,5,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g109,[0,7,6,8,1,5,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T012.g108,[2,7,6,8,0,4,5,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[7,1,5,2,8,6,3,4,0,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[2,7,6,8,3,0,5,4,1,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false]] 10 [37,35,34,20,18,17,0,0,0,0] [2,2,3,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N043

namespace EFLM36Bulk.D004N044
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g111,[8,0,2,6,7,4,1,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g148,[6,0,8,1,5,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g149,[8,5,6,1,0,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[7,2,0,4,8,6,3,5,1,9,10,11,12]⟩,⟨EFLM36Tree.T013.g116,[1,7,6,8,2,0,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[7,2,0,3,8,6,4,5,1,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false]] 10 [37,35,34,20,19,16,0,0,0,0] [2,2,3,1,0,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N044

namespace EFLM36Bulk.D004N045
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T017.g149,[1,7,8,6,5,0,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T017.g143,[0,6,7,5,1,8,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T017.g149,[8,5,1,6,7,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[7,1,0,5,8,6,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[1,7,6,8,2,0,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[1,7,6,8,2,5,4,3,0,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false]] 10 [37,35,34,21,18,16,0,0,0,0] [2,2,3,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N045

namespace EFLM36Bulk.D004N046
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g114,[2,7,8,6,4,0,5,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[2,7,8,6,0,4,5,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[1,7,8,6,5,0,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[1,7,8,6,0,5,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T015.g126,[1,7,8,6,0,3,4,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[2,7,8,6,1,0,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[2,7,8,6,1,0,5,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g109,[0,7,8,6,1,5,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T012.g108,[2,7,8,6,0,4,5,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[7,1,2,5,8,6,3,4,0,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[2,7,8,6,3,0,5,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T013.g116,[1,7,8,6,2,0,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[7,2,3,0,8,6,4,5,1,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[1,7,8,6,2,0,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[1,7,8,6,2,5,4,3,0,9,10,11,12]⟩,⟨EFLM36Tree.T013.g110,[2,7,6,8,0,1,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g133,[3,7,6,8,2,1,0,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T013.g110,[0,7,6,8,2,1,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g133,[3,7,6,8,1,2,0,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T013.g110,[0,7,6,8,1,2,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g129,[2,7,6,8,1,4,5,3,0,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [37,35,35,20,18,16,0,0,0,0] [2,2,2,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N046

namespace EFLM36Bulk.D004N051
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [36,34,32,20,19,17,0,0,0,0] [3,3,4,1,0,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N051

namespace EFLM36Bulk.D004N052
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,false,false,true,false,true,false,false,false,false]] 10 [36,34,32,21,18,17,0,0,0,0] [3,3,4,0,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N052

namespace EFLM36Bulk.D004N053
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [36,34,32,21,19,16,0,0,0,0] [3,3,4,0,0,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N053

namespace EFLM36Bulk.D004N054
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T017.g148,[6,1,8,0,7,5,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g111,[8,6,2,0,4,7,1,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T013.g111,[8,2,6,0,7,4,1,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g148,[6,8,1,0,5,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g148,[1,6,8,7,0,5,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g145,[5,0,7,8,6,1,2,3,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,false,true,false,false,true,false,false,false,false]] 10 [36,34,33,20,18,17,0,0,0,0] [3,3,3,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N054

namespace EFLM36Bulk.D004N055
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T017.g149,[6,1,8,0,7,5,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g149,[6,8,1,0,5,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g143,[5,0,7,8,6,1,2,3,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false]] 10 [36,34,33,20,19,16,0,0,0,0] [3,3,3,1,0,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N055

namespace EFLM36Bulk.D004N056
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T017.g149,[1,6,8,7,0,5,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g143,[0,5,7,6,8,1,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g149,[8,6,1,5,0,7,4,2,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [36,34,33,21,18,16,0,0,0,0] [3,3,3,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N056
