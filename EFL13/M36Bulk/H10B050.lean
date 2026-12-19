module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.R
public import EFL13.M36Tree.T009
public import EFL13.M36Tree.T010
public import EFL13.M36Tree.T011
public import EFL13.M36Tree.T012
public import EFL13.M36Tree.T013
public import EFL13.M36Tree.T014
public import EFL13.M36Tree.T015
public import EFL13.M36Tree.T016
public import EFL13.M36Tree.T017
public import EFL13.M36Tree.T018
@[expose] public section

namespace EFLM36Bulk.D004N128
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g112,[8,4,0,6,5,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g102,[8,6,2,4,5,7,3,0,1,9,10,11,12]⟩,⟨EFLM36Tree.T012.g104,[8,6,2,4,5,7,0,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[8,5,1,0,6,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[8,6,1,0,5,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[2,5,8,7,6,1,0,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g136,[8,6,3,1,0,7,2,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[3,0,8,7,6,2,5,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[8,6,3,2,0,7,1,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T012.g108,[8,6,0,2,4,7,1,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[8,6,1,0,5,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[8,6,2,1,5,7,4,0,3,9,10,11,12]⟩,⟨EFLM36Tree.T011.g101,[8,5,1,0,6,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[4,0,8,7,1,6,5,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[4,7,1,0,8,6,3,5,2,9,10,11,12]⟩,⟨EFLM36Tree.T016.g138,[8,6,2,0,5,7,3,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g87,[8,6,1,2,5,7,0,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g87,[8,5,1,2,6,7,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g84,[8,5,1,2,6,7,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T018.g154,[4,1,7,8,0,3,5,6,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [38,37,33,18,16,16,0,0,0,0] [2,2,3,1,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N128

namespace EFLM36Bulk.D004N129
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g105,[8,4,6,0,5,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g105,[0,4,6,8,7,5,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g140,[6,5,0,8,1,7,2,3,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [39,36,32,18,17,16,0,0,0,0] [1,3,4,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N129

namespace EFLM36Bulk.D004N130
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g106,[0,4,6,8,7,5,1,2,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [39,36,32,19,16,16,0,0,0,0] [1,3,4,0,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N130

namespace EFLM36Bulk.D004N131
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g105,[8,4,0,6,5,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g105,[0,4,8,6,7,5,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g106,[0,4,8,6,7,5,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[8,6,0,4,5,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[8,6,1,4,0,7,2,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[3,0,6,8,7,2,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[8,6,1,4,5,7,2,0,3,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[0,6,8,4,7,5,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[1,6,8,4,7,0,2,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[1,6,8,4,7,5,2,3,0,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[6,0,3,8,2,7,5,1,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [39,36,33,18,16,16,0,0,0,0] [1,3,3,1,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N131

namespace EFLM36Bulk.D004N132
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T016.g140,[6,5,8,0,1,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[0,6,4,8,7,5,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[1,6,4,8,7,0,2,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[1,6,4,8,7,5,2,3,0,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[6,0,8,3,2,7,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T014.g125,[0,7,3,5,8,6,2,1,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [39,37,32,18,16,16,0,0,0,0] [1,2,4,1,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N132

namespace EFLM36Bulk.D004N134
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T011.g100,[1,8,6,5,7,0,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[1,8,5,6,7,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[1,8,5,6,7,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[8,1,5,6,0,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[8,1,6,5,0,7,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[8,1,5,6,0,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T011.g99,[8,0,5,4,6,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g138,[2,5,7,8,6,0,1,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[8,1,6,4,0,7,3,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[1,8,6,4,7,0,3,2,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [38,36,34,17,17,16,0,0,0,0] [2,3,3,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N134

namespace EFLM36Bulk.D004N135
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T010.g86,[1,8,6,5,7,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[1,8,5,6,7,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[1,8,6,5,7,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T011.g101,[1,8,5,6,7,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g87,[1,8,6,5,7,2,0,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g87,[1,8,5,6,7,2,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g84,[1,8,5,6,7,2,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T012.g104,[8,2,5,6,4,7,3,0,1,9,10,11,12]⟩,⟨EFLM36Tree.T013.g112,[8,0,5,4,6,7,2,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g136,[8,3,0,6,1,7,5,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[3,8,6,0,7,2,1,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[2,8,6,5,7,1,4,0,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[8,2,5,6,1,7,0,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[8,3,0,6,2,7,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T012.g102,[8,2,5,6,4,7,3,0,1,9,10,11,12]⟩,⟨EFLM36Tree.T012.g108,[8,0,4,6,2,7,1,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[8,4,0,1,6,7,5,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T016.g138,[2,8,6,5,7,0,3,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[1,4,7,8,6,0,3,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T018.g154,[7,4,1,0,3,8,5,6,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [38,36,35,17,16,16,0,0,0,0] [2,3,2,1,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N135

namespace EFLM36Bulk.D004N136
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T011.g100,[8,1,5,6,0,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[8,1,6,5,0,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[8,1,6,5,0,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g112,[8,0,4,5,6,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g104,[8,2,6,5,4,7,0,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T016.g136,[8,3,6,0,1,7,2,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[2,8,5,6,7,1,0,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[3,8,0,6,7,2,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[8,3,6,0,2,7,1,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[8,2,6,5,1,7,4,0,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g102,[8,2,6,5,4,7,3,0,1,9,10,11,12]⟩,⟨EFLM36Tree.T012.g108,[8,0,6,4,2,7,1,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T011.g101,[8,1,5,6,0,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g87,[8,1,6,5,2,7,0,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g87,[8,1,5,6,2,7,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g84,[8,1,5,6,2,7,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[4,8,0,1,7,6,5,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[4,1,7,8,0,6,3,5,2,9,10,11,12]⟩,⟨EFLM36Tree.T016.g138,[8,2,6,5,0,7,3,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T018.g154,[4,7,1,0,8,3,5,6,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [38,37,34,17,16,16,0,0,0,0] [2,2,3,1,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N136

namespace EFLM36Bulk.D004N137
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T011.g99,[8,0,4,5,6,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g138,[2,5,8,7,6,0,1,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[8,1,4,6,0,7,3,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[1,8,4,6,7,0,3,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[8,4,1,0,6,7,5,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T016.g138,[2,8,5,6,7,0,3,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[1,4,8,7,6,0,3,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T018.g154,[7,4,0,1,3,8,5,6,2,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[4,8,1,0,7,6,5,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[4,1,8,7,0,6,3,5,2,9,10,11,12]⟩,⟨EFLM36Tree.T016.g138,[8,2,5,6,0,7,3,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T018.g154,[4,7,0,1,8,3,5,6,2,9,10,11,12]⟩,⟨EFLM36Tree.T018.g154,[4,0,7,8,1,3,5,6,2,9,10,11,12]⟩,⟨EFLM36Tree.R.g150,[1,5,7,8,6,2,0,3,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [38,37,35,16,16,16,0,0,0,0] [2,2,2,2,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N137

namespace EFLM36Bulk.D004N138
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g105,[8,0,4,6,5,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g105,[0,8,4,6,7,5,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g106,[0,8,4,6,7,5,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[8,0,6,4,5,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[8,1,6,4,0,7,2,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[3,6,0,8,7,2,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[8,1,6,4,5,7,2,0,3,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[0,8,6,4,7,5,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[1,8,6,4,7,0,2,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[1,8,6,4,7,5,2,3,0,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[6,3,0,8,2,7,5,1,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [39,36,34,17,16,16,0,0,0,0] [1,3,3,1,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N138

namespace EFLM36Bulk.D004N139
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T009.g85,[8,0,4,6,5,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[8,1,4,6,0,7,2,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[3,6,8,0,7,2,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[8,1,4,6,5,7,2,0,3,9,10,11,12]⟩,⟨EFLM36Tree.T014.g125,[8,0,3,5,6,7,2,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T012.g107,[0,4,6,8,7,1,2,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T017.g142,[6,1,4,8,0,7,3,5,2,9,10,11,12]⟩,⟨EFLM36Tree.T015.g129,[6,1,4,8,2,7,5,3,0,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [39,36,35,16,16,16,0,0,0,0] [1,3,2,2,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N139

namespace EFLM36Bulk.D004N140
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T009.g85,[0,8,4,6,7,5,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[1,8,4,6,7,0,2,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[1,8,4,6,7,5,2,3,0,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[6,3,8,0,2,7,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g142,[6,1,8,4,0,7,3,5,2,9,10,11,12]⟩,⟨EFLM36Tree.T015.g129,[6,1,8,4,2,7,5,3,0,9,10,11,12]⟩,⟨EFLM36Tree.T014.g125,[0,8,3,5,7,6,2,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T012.g107,[4,0,6,8,1,7,2,3,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [39,37,34,16,16,16,0,0,0,0] [1,2,3,2,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N140
