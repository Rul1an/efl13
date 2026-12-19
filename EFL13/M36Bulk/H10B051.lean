module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T001
public import EFL13.M36Tree.T002
public import EFL13.M36Tree.T009
public import EFL13.M36Tree.T012
public import EFL13.M36Tree.T013
public import EFL13.M36Tree.T014
public import EFL13.M36Tree.T015
public import EFL13.M36Tree.T016
public import EFL13.M36Tree.T017
@[expose] public section

namespace EFLM36Bulk.D004N142
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g103,[6,8,4,2,3,7,0,1,5,9,10,11,12]⟩,⟨EFLM36Tree.T017.g147,[6,8,0,1,2,7,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g147,[6,8,0,2,1,7,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[0,4,7,6,8,5,2,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[0,4,7,8,6,5,2,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T017.g142,[6,8,0,1,4,7,3,5,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [38,38,32,17,17,16,0,0,0,0] [2,2,4,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N142

namespace EFLM36Bulk.D004N143
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T017.g147,[6,8,1,0,2,7,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g103,[6,8,2,4,3,7,5,0,1,9,10,11,12]⟩,⟨EFLM36Tree.T017.g147,[6,8,2,0,1,7,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g147,[6,8,1,2,0,7,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g147,[6,8,2,1,0,7,5,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g133,[6,8,3,2,1,7,0,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g133,[6,8,3,1,2,7,0,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g133,[6,8,1,3,2,7,4,0,5,9,10,11,12]⟩,⟨EFLM36Tree.T013.g110,[6,8,2,0,1,7,5,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g110,[6,8,0,2,1,7,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g103,[6,8,2,3,4,7,5,0,1,9,10,11,12]⟩,⟨EFLM36Tree.T013.g110,[6,8,0,1,2,7,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g140,[6,8,1,5,0,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[1,4,7,6,8,5,3,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[1,4,7,6,8,0,3,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[6,8,2,0,3,7,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[1,4,7,8,6,5,3,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[1,4,7,8,6,0,3,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[6,8,2,3,0,7,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g129,[6,8,2,1,4,7,5,3,0,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [38,38,33,17,16,16,0,0,0,0] [2,2,3,1,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N143

namespace EFLM36Bulk.D004N144
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T016.g140,[6,8,5,0,1,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[0,4,6,8,7,5,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[1,4,6,8,7,0,2,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[1,4,6,8,7,5,2,3,0,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[6,8,0,3,2,7,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T014.g125,[0,3,7,5,8,6,2,1,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [39,38,32,17,16,16,0,0,0,0] [1,2,4,1,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N144

namespace EFLM36Bulk.D004N145
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T009.g85,[0,4,8,6,7,5,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[1,4,8,6,7,0,2,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[1,4,8,6,7,5,2,3,0,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[6,8,3,0,2,7,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g142,[6,8,1,4,0,7,3,5,2,9,10,11,12]⟩,⟨EFLM36Tree.T015.g129,[6,8,1,4,2,7,5,3,0,9,10,11,12]⟩,⟨EFLM36Tree.T014.g125,[0,3,8,5,7,6,2,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T012.g107,[4,6,0,8,1,7,2,3,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [39,38,33,16,16,16,0,0,0,0] [1,2,3,2,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N145

namespace EFLM36Bulk.D004N146
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T014.g125,[0,3,5,7,8,6,2,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T014.g125,[0,3,5,8,7,6,2,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T012.g107,[4,6,8,0,1,7,2,3,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [39,39,32,16,16,16,0,0,0,0] [1,1,4,2,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N146

namespace EFLM36Bulk.D005N008
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T002.g24,[7,1,5,3,4,6,0,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g24,[1,7,5,3,6,4,0,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g22,[0,6,3,4,7,2,5,1,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [38,36,34,33,17,0,0,0,0,0] [2,3,3,3,1,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D005N008

namespace EFLM36Bulk.D005N009
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T002.g23,[6,0,4,3,1,7,5,2,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false]] 10 [38,36,35,32,17,0,0,0,0,0] [2,3,2,4,1,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D005N009

namespace EFLM36Bulk.D005N010
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T002.g24,[7,1,3,5,4,6,0,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g14,[5,4,1,2,0,7,6,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g23,[0,6,3,4,7,1,5,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g23,[6,3,1,0,4,5,7,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g24,[1,3,6,7,5,0,4,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g24,[3,1,7,6,0,5,4,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g22,[0,4,7,6,3,2,5,1,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [38,36,35,33,16,0,0,0,0,0] [2,3,2,3,2,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D005N010

namespace EFLM36Bulk.D005N011
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T002.g23,[0,6,4,3,7,1,5,2,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false]] 10 [38,37,34,32,17,0,0,0,0,0] [2,2,3,4,1,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D005N011

namespace EFLM36Bulk.D005N012
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T002.g24,[1,7,3,5,6,4,0,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g23,[6,0,3,4,1,7,5,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g23,[6,3,0,1,4,5,7,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g24,[1,3,7,6,5,0,4,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g24,[3,1,6,7,0,5,4,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g14,[4,5,1,2,7,0,6,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g22,[4,0,7,6,2,3,5,1,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [38,37,34,33,16,0,0,0,0,0] [2,2,3,3,2,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D005N012

namespace EFLM36Bulk.D005N013
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T002.g22,[0,6,4,3,7,2,5,1,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g22,[0,4,6,7,3,2,5,1,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g22,[4,0,6,7,2,3,5,1,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [38,37,35,32,16,0,0,0,0,0] [2,2,2,4,2,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D005N013

namespace EFLM36Bulk.D005N014
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [39,36,34,32,17,0,0,0,0,0] [1,3,3,4,1,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D005N014
