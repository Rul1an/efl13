module
public import EFL13.M36Bulk.H10B039
public import EFL13.M36Bulk.H10B040
public import EFL13.M36Bulk.H10B041
public import EFL13.M36Bulk.H10B042
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T010
public import EFL13.M36Tree.T011
public import EFL13.M36Tree.T012
public import EFL13.M36Tree.T013
public import EFL13.M36Tree.T015
public import EFL13.M36Tree.T016
public import EFL13.M36Tree.T017
public import EFL13.M36Tree.T035
public import EFL13.M36Tree.T038
public import EFL13.M36Tree.T045
public import EFL13.M36Tree.T049
public import EFL13.M36Tree.T054
public import EFL13.M36Tree.T057
public import EFL13.M36Tree.T058
@[expose] public section

namespace EFLM36Bulk.D003N361
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g290,[0,9,6,7,8,5,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T045.g372,[0,4,8,9,7,6,2,5,3,1,10,11,12]⟩,⟨EFLM36Tree.T045.g373,[0,4,8,9,7,6,2,3,5,1,10,11,12]⟩,⟨EFLM36Tree.T045.g371,[0,4,8,9,7,6,3,2,1,5,10,11,12]⟩,⟨EFLM36Tree.T045.g373,[0,4,9,8,7,6,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T045.g372,[0,4,9,8,7,6,3,2,5,1,10,11,12]⟩,⟨EFLM36Tree.T045.g371,[0,4,9,8,7,6,3,2,1,5,10,11,12]⟩,⟨EFLM36Tree.T054.g440,[0,4,8,9,1,5,2,3,6,7,10,11,12]⟩,⟨EFLM36Tree.T057.g467,[0,3,8,9,1,6,2,5,4,7,10,11,12]⟩,⟨EFLM36Tree.T054.g439,[0,4,9,8,6,5,3,2,1,7,10,11,12]⟩,⟨EFLM36Tree.T054.g439,[0,4,8,9,6,5,2,3,1,7,10,11,12]⟩,⟨EFLM36Tree.T038.g312,[7,9,0,1,8,4,5,2,3,6,10,11,12]⟩,⟨EFLM36Tree.T049.g405,[6,7,9,0,8,2,3,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[0,3,7,9,8,6,1,4,2,5,10,11,12]⟩,⟨EFLM36Tree.T054.g444,[0,4,7,9,8,5,3,1,2,6,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[0,3,9,7,8,6,1,4,2,5,10,11,12]⟩,⟨EFLM36Tree.T054.g444,[0,4,9,7,8,5,3,1,2,6,10,11,12]⟩,⟨EFLM36Tree.T054.g445,[6,7,2,9,8,3,4,1,0,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [19,19,16,11,8,8,8,8,0,0,0] [2,2,4,0,2,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N361

namespace EFLM36Bulk.D003N362
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,19,17,10,8,8,8,8,0,0,0] [2,2,3,1,2,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N363.done,EFLM36Bulk.D003N372.done,EFLM36Bulk.D003N373.done,EFLM36Bulk.D003N381.done,EFLM36Bulk.D003N382.done,EFLM36Bulk.D003N383.done,EFLM36Bulk.D003N384.done,True.intro⟩
end EFLM36Bulk.D003N362

namespace EFLM36Bulk.D003N386
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false]] 11 [18,18,18,9,9,9,8,8,0,0,0] [3,3,3,1,1,1,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,true,false,false,true,true,false,false,false],[false,false,true,true,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,true,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N387.done,EFLM36Bulk.D003N388.done,EFLM36Bulk.D003N389.done,EFLM36Bulk.D003N390.done,EFLM36Bulk.D003N391.done,EFLM36Bulk.D003N392.done,EFLM36Bulk.D003N393.done,EFLM36Bulk.D003N394.done,True.intro⟩
end EFLM36Bulk.D003N386

namespace EFLM36Bulk.D003N395
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [19,18,18,9,9,8,8,8,0,0,0] [2,3,3,1,1,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false,false],[false,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N396.done,EFLM36Bulk.D003N397.done,EFLM36Bulk.D003N398.done,EFLM36Bulk.D003N399.done,EFLM36Bulk.D003N408.done,EFLM36Bulk.D003N409.done,True.intro⟩
end EFLM36Bulk.D003N395

namespace EFLM36Bulk.D003N410
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [19,19,18,9,8,8,8,8,0,0,0] [2,2,3,1,2,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N411.done,EFLM36Bulk.D003N420.done,EFLM36Bulk.D003N421.done,EFLM36Bulk.D003N429.done,EFLM36Bulk.D003N430.done,EFLM36Bulk.D003N431.done,EFLM36Bulk.D003N432.done,True.intro⟩
end EFLM36Bulk.D003N410

namespace EFLM36Bulk.D003N433
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,19,19,8,8,8,8,8,0,0,0] [2,2,2,2,2,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,true,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N434.done,EFLM36Bulk.D003N435.done,EFLM36Bulk.D003N436.done,True.intro⟩
end EFLM36Bulk.D003N433

namespace EFLM36Bulk.D004N003
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false]] 11 [18,16,16,16,11,11,9,0,0,0,0] [3,4,4,4,0,0,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N003

namespace EFLM36Bulk.D004N004
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g105,[7,5,0,8,6,4,3,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T012.g105,[7,5,0,8,4,6,3,1,2,9,10,11,12]⟩]
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[false,true,false,false,true,false,true,false,false,false,false]] 11 [18,17,16,16,11,10,9,0,0,0,0] [3,3,4,4,0,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N004

namespace EFLM36Bulk.D004N005
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g106,[7,5,0,8,4,6,2,3,1,9,10,11,12]⟩]
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false]] 11 [18,17,16,16,11,11,8,0,0,0,0] [3,3,4,4,0,0,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N005

namespace EFLM36Bulk.D004N006
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g113,[7,0,2,8,4,6,1,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[7,1,5,8,6,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[7,5,1,8,0,6,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T012.g103,[7,2,3,6,8,4,0,1,5,9,10,11,12]⟩,⟨EFLM36Tree.T017.g147,[7,2,1,6,8,0,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[0,7,8,1,2,6,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[0,7,8,2,1,6,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g116,[0,7,8,1,2,6,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[7,0,1,6,8,5,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[7,0,1,5,8,6,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[7,0,1,8,6,5,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[7,0,1,8,5,6,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[7,2,3,6,8,0,1,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[5,7,8,1,4,6,2,0,3,9,10,11,12]⟩]
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false]] 11 [18,17,17,16,10,10,9,0,0,0,0] [3,3,3,4,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N006

namespace EFLM36Bulk.D004N007
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T017.g146,[7,1,5,8,6,0,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[7,5,1,8,0,6,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g144,[7,1,5,8,6,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g147,[7,1,2,6,8,0,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T012.g109,[5,7,8,0,1,6,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[0,7,8,1,2,6,3,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[0,7,8,2,1,6,3,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[7,0,1,6,8,5,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[7,0,1,8,6,5,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[0,7,8,1,4,6,3,5,2,9,10,11,12]⟩]
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false]] 11 [18,17,17,16,11,10,8,0,0,0,0] [3,3,3,4,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N007

namespace EFLM36Bulk.D004N008
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [18,17,17,17,10,10,8,0,0,0,0] [3,3,3,3,1,1,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,true,false,false,false,false],[true,false,false,true,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D004N009.done,EFLM36Bulk.D004N010.done,EFLM36Bulk.D004N011.done,EFLM36Bulk.D004N012.done,EFLM36Bulk.D004N013.done,EFLM36Bulk.D004N014.done,True.intro⟩
end EFLM36Bulk.D004N008
