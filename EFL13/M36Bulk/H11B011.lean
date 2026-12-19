module
public import EFL13.M36Bulk.H10B044
public import EFL13.M36Bulk.H10B045
public import EFL13.M36Bulk.H10B046
public import EFL13.M36Bulk.H10B047
public import EFL13.M36Bulk.H10B048
public import EFL13.M36Bulk.H10B049
public import EFL13.M36Bulk.H10B050
public import EFL13.M36Census.Batch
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

namespace EFLM36Bulk.D004N050
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false]] 11 [19,18,17,16,10,9,8,0,0,0,0] [2,3,3,4,1,1,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false,false],[false,false,false,true,false,true,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,false,true,false,false,true,false,false,false,false],[false,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D004N051.done,EFLM36Bulk.D004N052.done,EFLM36Bulk.D004N053.done,EFLM36Bulk.D004N054.done,EFLM36Bulk.D004N055.done,EFLM36Bulk.D004N056.done,EFLM36Bulk.D004N057.done,EFLM36Bulk.D004N058.done,EFLM36Bulk.D004N059.done,EFLM36Bulk.D004N060.done,EFLM36Bulk.D004N061.done,EFLM36Bulk.D004N062.done,EFLM36Bulk.D004N063.done,EFLM36Bulk.D004N064.done,EFLM36Bulk.D004N065.done,True.intro⟩
end EFLM36Bulk.D004N050

namespace EFLM36Bulk.D004N066
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T017.g143,[0,7,5,6,1,8,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g149,[1,8,6,7,5,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g149,[8,1,6,5,7,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[7,0,5,1,8,6,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[1,6,8,7,0,5,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[0,6,8,7,1,5,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[1,6,8,7,2,0,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[1,6,8,7,2,5,4,3,0,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[0,7,5,8,1,6,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[6,1,8,0,7,5,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[6,1,8,2,7,0,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[6,0,8,1,7,5,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[6,1,8,2,7,5,4,3,0,9,10,11,12]⟩,⟨EFLM36Tree.T017.g144,[6,0,8,1,5,7,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T016.g138,[6,0,8,2,5,7,3,1,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false]] 11 [19,18,17,16,11,8,8,0,0,0,0] [2,3,3,4,0,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N066

namespace EFLM36Bulk.D004N067
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [19,18,17,17,10,8,8,0,0,0,0] [2,3,3,3,1,2,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D004N068.done,EFLM36Bulk.D004N069.done,EFLM36Bulk.D004N070.done,EFLM36Bulk.D004N071.done,EFLM36Bulk.D004N072.done,EFLM36Bulk.D004N073.done,EFLM36Bulk.D004N074.done,EFLM36Bulk.D004N075.done,True.intro⟩
end EFLM36Bulk.D004N067

namespace EFLM36Bulk.D004N076
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T016.g135,[5,0,7,8,1,6,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[4,0,7,8,2,6,1,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[0,4,7,8,2,6,5,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[5,0,7,8,1,6,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[0,5,7,8,1,6,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g135,[5,0,8,7,1,6,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[4,0,8,7,2,6,1,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[0,4,8,7,2,6,5,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[5,0,8,7,1,6,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[0,5,8,7,1,6,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T018.g155,[0,3,7,8,2,1,4,6,5,9,10,11,12]⟩,⟨EFLM36Tree.T018.g155,[0,3,7,8,1,2,4,6,5,9,10,11,12]⟩,⟨EFLM36Tree.T018.g151,[5,1,7,8,0,3,2,6,4,9,10,11,12]⟩,⟨EFLM36Tree.T018.g153,[3,0,7,8,5,1,6,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T018.g153,[0,3,7,8,5,1,4,6,2,9,10,11,12]⟩,⟨EFLM36Tree.T018.g153,[3,0,7,8,1,5,6,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T018.g153,[0,3,7,8,1,5,4,6,2,9,10,11,12]⟩,⟨EFLM36Tree.T012.g105,[4,6,8,0,5,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g105,[4,6,0,8,7,5,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g140,[5,0,6,8,1,7,2,3,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false]] 11 [19,19,16,16,10,9,8,0,0,0,0] [2,2,4,4,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N076

namespace EFLM36Bulk.D004N077
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T015.g126,[0,3,7,8,1,6,5,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g126,[0,3,8,7,1,6,5,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T018.g152,[0,3,7,8,1,2,4,5,6,9,10,11,12]⟩,⟨EFLM36Tree.T018.g151,[0,3,7,8,5,1,4,2,6,9,10,11,12]⟩,⟨EFLM36Tree.T012.g106,[4,6,0,8,7,5,1,2,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false]] 11 [19,19,16,16,11,8,8,0,0,0,0] [2,2,4,4,0,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N077

namespace EFLM36Bulk.D004N078
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,19,17,16,10,8,8,0,0,0,0] [2,2,3,4,1,2,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D004N079.done,EFLM36Bulk.D004N080.done,EFLM36Bulk.D004N081.done,EFLM36Bulk.D004N082.done,EFLM36Bulk.D004N083.done,EFLM36Bulk.D004N084.done,EFLM36Bulk.D004N085.done,EFLM36Bulk.D004N086.done,EFLM36Bulk.D004N087.done,EFLM36Bulk.D004N088.done,EFLM36Bulk.D004N089.done,True.intro⟩
end EFLM36Bulk.D004N078

namespace EFLM36Bulk.D004N091
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T011.g101,[1,7,5,8,6,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[8,5,6,0,4,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T011.g101,[1,7,8,5,6,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[8,5,0,6,4,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[8,5,0,4,6,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T014.g125,[8,6,0,3,5,7,2,1,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false]] 11 [18,18,18,16,9,9,9,0,0,0,0] [3,3,3,4,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N091

namespace EFLM36Bulk.D004N092
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false]] 11 [18,18,18,17,9,9,8,0,0,0,0] [3,3,3,3,1,1,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,true,false,false,false,false],[false,false,true,true,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D004N093.done,EFLM36Bulk.D004N094.done,EFLM36Bulk.D004N095.done,EFLM36Bulk.D004N096.done,EFLM36Bulk.D004N097.done,EFLM36Bulk.D004N098.done,EFLM36Bulk.D004N099.done,EFLM36Bulk.D004N100.done,EFLM36Bulk.D004N101.done,EFLM36Bulk.D004N102.done,True.intro⟩
end EFLM36Bulk.D004N092

namespace EFLM36Bulk.D004N103
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false]] 11 [19,18,18,16,9,9,8,0,0,0,0] [2,3,3,4,1,1,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,false,true,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,false,true,false,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D004N104.done,EFLM36Bulk.D004N105.done,EFLM36Bulk.D004N106.done,EFLM36Bulk.D004N107.done,EFLM36Bulk.D004N108.done,EFLM36Bulk.D004N109.done,EFLM36Bulk.D004N110.done,EFLM36Bulk.D004N111.done,True.intro⟩
end EFLM36Bulk.D004N103

namespace EFLM36Bulk.D004N112
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [19,18,18,17,9,8,8,0,0,0,0] [2,3,3,3,1,2,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D004N113.done,EFLM36Bulk.D004N114.done,EFLM36Bulk.D004N115.done,EFLM36Bulk.D004N116.done,EFLM36Bulk.D004N117.done,EFLM36Bulk.D004N118.done,EFLM36Bulk.D004N119.done,EFLM36Bulk.D004N120.done,True.intro⟩
end EFLM36Bulk.D004N112

namespace EFLM36Bulk.D004N121
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false]] 11 [19,19,18,16,9,8,8,0,0,0,0] [2,2,3,4,1,2,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D004N122.done,EFLM36Bulk.D004N123.done,EFLM36Bulk.D004N124.done,EFLM36Bulk.D004N125.done,EFLM36Bulk.D004N126.done,EFLM36Bulk.D004N127.done,EFLM36Bulk.D004N128.done,EFLM36Bulk.D004N129.done,EFLM36Bulk.D004N130.done,EFLM36Bulk.D004N131.done,EFLM36Bulk.D004N132.done,True.intro⟩
end EFLM36Bulk.D004N121

namespace EFLM36Bulk.D004N133
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [19,19,18,17,8,8,8,0,0,0,0] [2,2,3,3,2,2,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D004N134.done,EFLM36Bulk.D004N135.done,EFLM36Bulk.D004N136.done,EFLM36Bulk.D004N137.done,EFLM36Bulk.D004N138.done,EFLM36Bulk.D004N139.done,EFLM36Bulk.D004N140.done,True.intro⟩
end EFLM36Bulk.D004N133
