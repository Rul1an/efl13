module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T009
public import EFL13.M36Tree.T010
public import EFL13.M36Tree.T011
public import EFL13.M36Tree.T012
public import EFL13.M36Tree.T013
public import EFL13.M36Tree.T015
public import EFL13.M36Tree.T016
public import EFL13.M36Tree.T017
@[expose] public section

namespace EFLM36Bulk.D004N101
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g109,[8,5,6,0,1,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[8,0,6,1,2,7,3,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[8,0,6,2,1,7,3,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T012.g105,[0,7,4,6,8,5,1,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T012.g105,[0,7,4,8,6,5,1,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[8,5,6,1,4,7,2,0,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false]] 10 [37,37,34,19,18,16,0,0,0,0] [2,2,3,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N101

namespace EFLM36Bulk.D004N102
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T010.g88,[1,7,8,5,6,0,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[1,7,8,6,5,0,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[1,7,8,5,6,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[1,7,8,6,5,0,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[1,7,8,6,5,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g84,[1,7,8,5,6,2,0,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g87,[1,7,8,6,5,2,3,4,0,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[1,7,8,5,6,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g87,[1,7,8,5,6,2,3,4,0,9,10,11,12]⟩,⟨EFLM36Tree.T012.g106,[0,7,8,4,6,5,2,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T012.g105,[0,7,8,6,4,5,1,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[3,7,6,0,8,2,1,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[8,0,1,6,4,7,3,5,2,9,10,11,12]⟩,⟨EFLM36Tree.T012.g105,[0,7,8,4,6,5,1,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[8,5,1,6,4,7,2,0,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[3,7,6,8,0,2,1,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[8,0,1,4,6,7,3,5,2,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[8,5,1,4,6,7,2,0,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g107,[0,7,4,6,8,1,2,3,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [37,37,35,18,18,16,0,0,0,0] [2,2,2,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N102

namespace EFLM36Bulk.D004N104
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,true,false,true,false,false,false,false]] 10 [36,36,32,19,18,17,0,0,0,0] [3,3,4,0,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N104

namespace EFLM36Bulk.D004N105
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [36,36,32,19,19,16,0,0,0,0] [3,3,4,0,0,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N105

namespace EFLM36Bulk.D004N106
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g114,[8,6,2,0,4,7,1,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[8,6,2,4,0,7,1,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g135,[8,6,1,5,0,7,2,3,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,true,false,false,true,false,false,false,false]] 10 [36,36,33,18,18,17,0,0,0,0] [3,3,3,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N106

namespace EFLM36Bulk.D004N107
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T015.g126,[8,6,1,0,3,7,4,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[8,6,1,0,5,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[8,6,1,5,0,7,4,2,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [36,36,33,19,18,16,0,0,0,0] [3,3,3,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N107

namespace EFLM36Bulk.D004N108
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g102,[8,4,6,2,5,7,0,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g112,[8,6,4,0,5,7,2,3,1,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false]] 10 [37,36,32,18,18,17,0,0,0,0] [2,3,4,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N108

namespace EFLM36Bulk.D004N109
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g104,[8,4,6,2,5,7,0,1,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [37,36,32,19,18,16,0,0,0,0] [2,3,4,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N109

namespace EFLM36Bulk.D004N110
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T011.g100,[1,6,8,5,7,0,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[1,5,8,6,7,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[1,5,8,6,7,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[8,5,1,6,0,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[8,6,1,5,0,7,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[8,5,1,6,0,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T011.g99,[8,5,0,4,6,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g138,[2,7,5,8,6,0,1,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[8,6,1,4,0,7,3,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[1,6,8,4,7,0,3,2,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [37,36,33,18,18,16,0,0,0,0] [2,3,3,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N110

namespace EFLM36Bulk.D004N111
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g103,[6,4,8,2,3,7,0,1,5,9,10,11,12]⟩,⟨EFLM36Tree.T017.g147,[6,0,8,1,2,7,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g147,[6,0,8,2,1,7,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[0,7,4,6,8,5,2,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[0,7,4,8,6,5,2,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T017.g142,[6,0,8,1,4,7,3,5,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [37,37,32,18,18,16,0,0,0,0] [2,2,4,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N111

namespace EFLM36Bulk.D004N113
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T016.g135,[8,1,6,5,0,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[8,2,6,4,0,7,5,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[8,2,6,0,4,7,5,1,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [36,36,34,18,17,17,0,0,0,0] [3,3,3,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N113

namespace EFLM36Bulk.D004N114
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T015.g126,[8,1,6,0,3,7,4,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[8,1,6,0,5,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[8,1,6,5,0,7,4,2,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [36,36,34,19,17,16,0,0,0,0] [3,3,3,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N114
