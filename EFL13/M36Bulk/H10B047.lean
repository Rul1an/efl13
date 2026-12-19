module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T009
public import EFL13.M36Tree.T010
public import EFL13.M36Tree.T011
public import EFL13.M36Tree.T012
public import EFL13.M36Tree.T013
public import EFL13.M36Tree.T014
public import EFL13.M36Tree.T015
public import EFL13.M36Tree.T016
public import EFL13.M36Tree.T018
@[expose] public section

namespace EFLM36Bulk.D004N086
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g105,[4,8,6,0,5,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g105,[4,0,6,8,7,5,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g140,[5,6,0,8,1,7,2,3,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [39,34,32,20,17,16,0,0,0,0] [1,3,4,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N086

namespace EFLM36Bulk.D004N087
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g106,[4,0,6,8,7,5,1,2,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [39,34,32,21,16,16,0,0,0,0] [1,3,4,0,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N087

namespace EFLM36Bulk.D004N088
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g105,[4,8,0,6,5,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g105,[4,0,8,6,7,5,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g106,[4,0,8,6,7,5,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[6,8,0,4,5,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[6,8,1,4,0,7,2,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[0,3,6,8,7,2,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[6,8,1,4,5,7,2,0,3,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[6,0,8,4,7,5,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[6,1,8,4,7,0,2,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[6,1,8,4,7,5,2,3,0,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[0,6,3,8,2,7,5,1,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [39,34,33,20,16,16,0,0,0,0] [1,3,3,1,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N088

namespace EFLM36Bulk.D004N089
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T016.g140,[5,6,8,0,1,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[6,0,4,8,7,5,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[6,1,4,8,7,0,2,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[6,1,4,8,7,5,2,3,0,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[0,6,8,3,2,7,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T014.g125,[7,0,3,5,8,6,2,1,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [39,35,32,20,16,16,0,0,0,0] [1,2,4,1,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N089

namespace EFLM36Bulk.D004N093
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false]] 10 [36,36,34,19,19,17,0,0,0,0] [3,3,3,0,0,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N093

namespace EFLM36Bulk.D004N094
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T018.g155,[7,1,2,3,0,8,5,4,6,9,10,11,12]⟩,⟨EFLM36Tree.T018.g155,[7,1,2,0,3,8,5,4,6,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false]] 10 [36,36,35,19,18,17,0,0,0,0] [3,3,2,0,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N094

namespace EFLM36Bulk.D004N095
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T018.g152,[7,1,2,0,3,8,5,6,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false]] 10 [36,36,35,19,19,16,0,0,0,0] [3,3,2,0,0,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N095

namespace EFLM36Bulk.D004N096
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T010.g88,[1,7,5,8,6,0,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[1,7,6,8,5,0,3,2,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false]] 10 [37,36,34,19,18,17,0,0,0,0] [2,3,3,0,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N096

namespace EFLM36Bulk.D004N097
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T010.g86,[1,7,5,8,6,0,2,3,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false]] 10 [37,36,34,19,19,16,0,0,0,0] [2,3,3,0,0,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N097

namespace EFLM36Bulk.D004N098
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T018.g152,[7,1,0,3,2,8,5,6,4,9,10,11,12]⟩,⟨EFLM36Tree.T018.g155,[7,1,3,0,2,8,4,5,6,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[8,0,1,6,2,7,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T012.g109,[8,5,0,6,1,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[8,0,1,6,2,7,3,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[1,7,6,8,5,0,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[1,7,6,8,5,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g84,[1,7,5,8,6,2,0,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g87,[1,7,6,8,5,2,3,4,0,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false]] 10 [37,36,35,18,18,17,0,0,0,0] [2,3,2,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N098

namespace EFLM36Bulk.D004N099
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T018.g155,[7,1,0,3,2,8,4,5,6,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[8,0,2,6,1,7,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g116,[8,0,1,6,2,7,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[8,0,2,6,1,7,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[1,7,5,8,6,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g87,[1,7,5,8,6,2,3,4,0,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] 10 [37,36,35,19,18,16,0,0,0,0] [2,3,2,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N099

namespace EFLM36Bulk.D004N100
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T015.g132,[8,0,6,1,2,7,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[8,0,6,2,1,7,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g116,[8,0,6,1,2,7,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g106,[0,7,4,6,8,5,2,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T012.g105,[0,7,6,4,8,5,1,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T012.g106,[0,7,4,8,6,5,2,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T012.g105,[0,7,6,8,4,5,1,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[3,7,0,6,8,2,1,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[8,0,6,1,4,7,3,5,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false]] 10 [37,37,34,18,18,17,0,0,0,0] [2,2,3,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N100
