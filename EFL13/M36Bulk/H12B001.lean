module
public import EFL13.M36Bulk.H11B008
public import EFL13.M36Bulk.H11B009
public import EFL13.M36Bulk.H11B010
public import EFL13.M36Bulk.H11B011
public import EFL13.M36Bulk.H11B012
public import EFL13.M36Bulk.H11B013
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T001
public import EFL13.M36Tree.T002
public import EFL13.M36Tree.T009
public import EFL13.M36Tree.T011
public import EFL13.M36Tree.T014
public import EFL13.M36Tree.T016
public import EFL13.M36Tree.T058
public import EFL13.M36Tree.T059
public import EFL13.M36Tree.T062
public import EFL13.M36Tree.T063
public import EFL13.M36Tree.T064
@[expose] public section

namespace EFLM36Bulk.D003N175
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false]] 12 [9,9,9,8,5,4,4,4,4,0,0,0] [3,3,3,4,1,2,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N176.done,EFLM36Bulk.D003N192.done,EFLM36Bulk.D003N193.done,EFLM36Bulk.D003N223.done,EFLM36Bulk.D003N232.done,EFLM36Bulk.D003N267.done,EFLM36Bulk.D003N275.done,EFLM36Bulk.D003N333.done,EFLM36Bulk.D003N338.done,EFLM36Bulk.D003N361.done,EFLM36Bulk.D003N362.done,True.intro⟩
end EFLM36Bulk.D003N175

namespace EFLM36Bulk.D003N385
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false]] 12 [9,9,9,9,4,4,4,4,4,0,0,0] [3,3,3,3,2,2,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N386.done,EFLM36Bulk.D003N395.done,EFLM36Bulk.D003N410.done,EFLM36Bulk.D003N433.done,True.intro⟩
end EFLM36Bulk.D003N385

namespace EFLM36Bulk.D004N001
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T016.g140,[7,1,6,8,5,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T011.g101,[7,1,5,8,6,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[5,8,6,0,4,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T011.g101,[7,1,8,5,6,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[5,8,0,6,4,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T009.g85,[5,8,0,4,6,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T014.g125,[6,8,0,3,5,7,2,1,4,9,10,11,12]⟩]
theorem done : Node [[true,false,false,false,false,true,true,true,false,false,false,false]] 12 [9,8,8,8,8,5,5,5,0,0,0,0] [3,4,4,4,4,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N001

namespace EFLM36Bulk.D004N002
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,false,false,true,true,false,false,false,false,false]] 12 [9,9,8,8,8,5,5,4,0,0,0,0] [3,3,4,4,4,1,1,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false,false,false],[false,true,false,false,true,false,true,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,false,true,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D004N003.done,EFLM36Bulk.D004N004.done,EFLM36Bulk.D004N005.done,EFLM36Bulk.D004N006.done,EFLM36Bulk.D004N007.done,EFLM36Bulk.D004N008.done,EFLM36Bulk.D004N015.done,EFLM36Bulk.D004N016.done,EFLM36Bulk.D004N017.done,EFLM36Bulk.D004N018.done,EFLM36Bulk.D004N019.done,True.intro⟩
end EFLM36Bulk.D004N002

namespace EFLM36Bulk.D004N028
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false]] 12 [9,9,9,8,8,5,4,4,0,0,0,0] [3,3,3,4,4,1,2,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false,false,false],[false,false,true,false,false,true,true,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D004N029.done,EFLM36Bulk.D004N030.done,EFLM36Bulk.D004N031.done,EFLM36Bulk.D004N032.done,EFLM36Bulk.D004N047.done,EFLM36Bulk.D004N048.done,EFLM36Bulk.D004N049.done,EFLM36Bulk.D004N050.done,EFLM36Bulk.D004N066.done,EFLM36Bulk.D004N067.done,EFLM36Bulk.D004N076.done,EFLM36Bulk.D004N077.done,EFLM36Bulk.D004N078.done,True.intro⟩
end EFLM36Bulk.D004N028

namespace EFLM36Bulk.D004N090
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false]] 12 [9,9,9,9,8,4,4,4,0,0,0,0] [3,3,3,3,4,2,2,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D004N091.done,EFLM36Bulk.D004N092.done,EFLM36Bulk.D004N103.done,EFLM36Bulk.D004N112.done,EFLM36Bulk.D004N121.done,EFLM36Bulk.D004N133.done,EFLM36Bulk.D004N141.done,True.intro⟩
end EFLM36Bulk.D004N090

namespace EFLM36Bulk.D005N001
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T001.g14,[0,6,5,7,1,2,4,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g22,[3,5,0,6,7,2,4,1,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g14,[0,5,6,7,1,2,4,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g14,[0,5,7,6,1,2,4,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g15,[1,5,6,7,2,0,3,4,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g15,[1,5,6,7,0,3,2,4,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g25,[1,6,5,7,0,2,4,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g25,[1,6,7,5,2,4,0,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g24,[5,0,7,1,3,4,6,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g24,[5,0,1,7,3,6,4,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g21,[0,7,4,6,1,2,5,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g25,[1,5,7,6,0,2,4,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g25,[1,7,5,6,2,4,0,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g22,[3,0,6,5,4,7,2,1,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g24,[5,7,1,0,3,4,6,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g24,[5,1,7,0,3,6,4,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g21,[0,4,6,7,1,2,5,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g23,[4,7,0,6,1,5,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g21,[5,1,7,2,4,6,0,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g23,[4,6,0,7,3,1,5,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g21,[5,7,1,2,0,4,6,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g23,[4,0,7,6,3,1,5,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g23,[4,0,6,7,3,1,5,2,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,false,true,false,false,false,false,false]] 12 [9,9,9,8,8,8,5,0,0,0,0,0] [3,3,3,4,4,4,1,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D005N001

namespace EFLM36Bulk.D005N002
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false]] 12 [9,9,9,9,8,8,4,0,0,0,0,0] [3,3,3,3,4,4,2,0,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D005N003.done,EFLM36Bulk.D005N004.done,EFLM36Bulk.D005N005.done,EFLM36Bulk.D005N006.done,EFLM36Bulk.D005N007.done,EFLM36Bulk.D005N018.done,True.intro⟩
end EFLM36Bulk.D005N002

namespace EFLM36Bulk.D006N001
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false]] 12 [5,5,5,5,5,5,4,4,4,4,4,4] [1,1,1,1,1,1,2,2,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D006N002.done,EFLM36Bulk.D006N033.done,True.intro⟩
end EFLM36Bulk.D006N001

namespace EFLM36Bulk.D007N001
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,true,true,false,false,false,false,false]] 12 [8,5,5,5,5,5,5,4,4,4,4,0] [4,1,1,1,1,1,1,2,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true,true,true,true,false],[true,false,false,false,false,false,true,true,true,false,false],[true,true,false,false,false,false,true,true,false,false,false],[true,true,true,false,false,false,true,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N002.done,EFLM36Bulk.D007N003.done,EFLM36Bulk.D007N008.done,EFLM36Bulk.D007N018.done,EFLM36Bulk.D007N019.done,True.intro⟩
end EFLM36Bulk.D007N001

namespace EFLM36Bulk.D007N020
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false]] 12 [9,5,5,5,5,5,4,4,4,4,4,0] [3,1,1,1,1,1,2,2,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N021.done,EFLM36Bulk.D007N048.done,EFLM36Bulk.D007N062.done,EFLM36Bulk.D007N063.done,True.intro⟩
end EFLM36Bulk.D007N020

namespace EFLM36Bulk.D008N001
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T058.g476,[10,8,9,3,4,5,6,0,7,1,2,11,12]⟩,⟨EFLM36Tree.T058.g478,[10,9,8,5,6,2,3,4,7,1,0,11,12]⟩,⟨EFLM36Tree.T058.g477,[10,9,8,5,6,1,2,3,4,0,7,11,12]⟩,⟨EFLM36Tree.T058.g478,[10,8,9,2,3,4,5,6,7,1,0,11,12]⟩,⟨EFLM36Tree.T059.g481,[10,8,9,1,2,3,4,5,6,0,7,11,12]⟩,⟨EFLM36Tree.T058.g477,[10,8,9,1,2,3,4,5,6,0,7,11,12]⟩,⟨EFLM36Tree.T062.g509,[10,8,9,4,5,0,6,1,7,2,3,11,12]⟩,⟨EFLM36Tree.T062.g512,[10,9,8,5,3,4,6,1,7,2,0,11,12]⟩,⟨EFLM36Tree.T062.g512,[10,9,8,5,3,4,1,7,6,2,0,11,12]⟩,⟨EFLM36Tree.T063.g515,[10,9,8,5,2,3,4,6,7,0,1,11,12]⟩,⟨EFLM36Tree.T062.g511,[10,9,8,5,2,3,4,1,7,0,6,11,12]⟩,⟨EFLM36Tree.T062.g512,[10,8,9,3,4,5,6,1,7,2,0,11,12]⟩,⟨EFLM36Tree.T062.g512,[10,8,9,3,4,5,1,7,6,2,0,11,12]⟩,⟨EFLM36Tree.T064.g527,[10,8,9,2,3,4,5,7,6,0,1,11,12]⟩,⟨EFLM36Tree.T064.g527,[10,8,9,2,3,4,5,6,7,0,1,11,12]⟩,⟨EFLM36Tree.T064.g524,[10,8,9,2,3,4,5,1,7,0,6,11,12]⟩,⟨EFLM36Tree.T059.g485,[10,8,9,3,4,5,6,0,1,2,7,11,12]⟩,⟨EFLM36Tree.T059.g487,[10,9,8,5,6,2,3,4,1,0,7,11,12]⟩,⟨EFLM36Tree.T063.g515,[10,8,9,2,3,4,5,6,7,0,1,11,12]⟩,⟨EFLM36Tree.T062.g511,[10,8,9,2,3,4,5,1,7,0,6,11,12]⟩,⟨EFLM36Tree.T059.g487,[10,8,9,2,3,4,5,6,1,0,7,11,12]⟩]
theorem done : Node [[false,false,true,true,true,true,true,true,false,false,false,false]] 12 [8,8,5,5,5,5,5,5,4,4,0,0] [4,4,1,1,1,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N001
