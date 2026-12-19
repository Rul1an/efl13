module
public import EFL13.M36Bulk.H10B052
public import EFL13.M36Bulk.H10B053
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T059
public import EFL13.M36Tree.T060
public import EFL13.M36Tree.T062
public import EFL13.M36Tree.T063
public import EFL13.M36Tree.T064
public import EFL13.M36Tree.T065
public import EFL13.M36Tree.T066
public import EFL13.M36Tree.T067
public import EFL13.M36Tree.T073
public import EFL13.M36Tree.T074
public import EFL13.M36Tree.T080
public import EFL13.M36Tree.T081
public import EFL13.M36Tree.T113
public import EFL13.M36Tree.T114
public import EFL13.M36Tree.T116
public import EFL13.M36Tree.T117
public import EFL13.M36Tree.T118
public import EFL13.M36Tree.T122
public import EFL13.M36Tree.T124
public import EFL13.M36Tree.T125
public import EFL13.M36Tree.T127
public import EFL13.M36Tree.T128
@[expose] public section

namespace EFLM36Bulk.D007N018
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T114.g923,[11,10,4,5,6,1,7,3,2,8,0,9,12]⟩,⟨EFLM36Tree.T114.g923,[11,10,4,5,6,1,3,7,2,8,9,0,12]⟩,⟨EFLM36Tree.T114.g923,[11,10,4,5,6,3,1,7,2,9,8,0,12]⟩,⟨EFLM36Tree.T114.g924,[11,10,4,5,6,7,2,3,1,0,9,8,12]⟩,⟨EFLM36Tree.T114.g924,[11,10,4,5,6,2,7,3,1,9,0,8,12]⟩,⟨EFLM36Tree.T113.g916,[11,10,4,5,6,2,3,7,0,8,9,1,12]⟩,⟨EFLM36Tree.T114.g924,[11,10,4,5,6,2,3,7,1,9,0,8,12]⟩,⟨EFLM36Tree.T113.g916,[11,10,4,5,6,2,7,3,0,8,9,1,12]⟩,⟨EFLM36Tree.T113.g915,[11,10,4,5,6,3,0,7,2,9,8,1,12]⟩,⟨EFLM36Tree.T113.g916,[11,10,4,5,6,7,2,3,0,8,9,1,12]⟩,⟨EFLM36Tree.T118.g954,[11,10,3,4,5,7,2,8,1,0,6,9,12]⟩,⟨EFLM36Tree.T113.g915,[11,10,4,5,6,0,7,3,2,9,8,1,12]⟩,⟨EFLM36Tree.T118.g954,[11,10,3,4,5,2,8,7,1,0,6,9,12]⟩]
theorem done : Node [[false,true,true,true,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,true,false,false,false,false]] 11 [11,11,11,10,10,10,9,8,8,8,0] [0,0,0,1,1,1,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N018

namespace EFLM36Bulk.D007N019
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T114.g927,[11,10,3,4,5,6,7,2,0,9,8,1,12]⟩,⟨EFLM36Tree.T114.g921,[11,10,3,4,5,6,1,2,9,0,7,8,12]⟩,⟨EFLM36Tree.T113.g919,[11,10,3,4,5,6,0,7,1,8,9,2,12]⟩]
theorem done : Node [[false,true,true,true,true,true,true,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] 11 [11,11,11,11,10,10,8,8,8,8,0] [0,0,0,0,1,1,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N019

namespace EFLM36Bulk.D007N021
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false]] 11 [10,10,10,10,10,9,9,9,8,8,0] [1,1,1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N022.done,EFLM36Bulk.D007N035.done,EFLM36Bulk.D007N043.done,True.intro⟩
end EFLM36Bulk.D007N021

namespace EFLM36Bulk.D007N048
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false]] 11 [11,10,10,10,10,9,9,8,8,8,0] [0,1,1,1,1,1,1,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N049.done,True.intro⟩
end EFLM36Bulk.D007N048

namespace EFLM36Bulk.D007N062
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T128.g1035,[11,10,4,5,6,3,7,2,0,9,1,8,12]⟩,⟨EFLM36Tree.T128.g1035,[11,10,4,5,3,6,7,2,9,0,1,8,12]⟩,⟨EFLM36Tree.T128.g1035,[11,10,4,5,3,7,6,2,9,1,0,8,12]⟩,⟨EFLM36Tree.T116.g939,[11,10,5,6,1,2,4,3,7,8,9,0,12]⟩,⟨EFLM36Tree.T116.g939,[11,10,5,6,1,4,2,3,7,9,8,0,12]⟩,⟨EFLM36Tree.T116.g939,[11,10,5,6,4,1,2,3,9,7,8,0,12]⟩,⟨EFLM36Tree.T116.g940,[11,10,5,6,2,3,4,1,8,9,7,0,12]⟩,⟨EFLM36Tree.T116.g940,[11,10,5,6,3,2,4,1,9,8,7,0,12]⟩,⟨EFLM36Tree.T127.g1030,[11,10,4,5,6,3,7,1,0,9,8,2,12]⟩,⟨EFLM36Tree.T116.g940,[11,10,5,6,3,4,2,1,9,8,7,0,12]⟩,⟨EFLM36Tree.T124.g1008,[11,10,4,5,2,3,7,1,9,0,6,8,12]⟩,⟨EFLM36Tree.T127.g1030,[11,10,4,5,6,7,3,1,0,9,8,2,12]⟩,⟨EFLM36Tree.T124.g1008,[11,10,4,5,2,7,3,1,9,0,6,8,12]⟩,⟨EFLM36Tree.T127.g1029,[11,10,4,5,6,1,7,3,0,9,8,2,12]⟩,⟨EFLM36Tree.T124.g1007,[11,10,4,5,3,1,7,2,9,0,6,8,12]⟩,⟨EFLM36Tree.T127.g1030,[11,10,4,5,7,6,3,1,0,9,8,2,12]⟩,⟨EFLM36Tree.T124.g1008,[11,10,4,5,7,2,3,1,9,0,6,8,12]⟩,⟨EFLM36Tree.T122.g986,[11,10,4,5,6,1,7,0,2,8,9,3,12]⟩,⟨EFLM36Tree.T127.g1029,[11,10,4,5,1,7,6,3,0,9,8,2,12]⟩,⟨EFLM36Tree.T124.g1007,[11,10,4,5,1,7,3,2,9,0,6,8,12]⟩,⟨EFLM36Tree.T122.g986,[11,10,4,5,1,7,6,0,2,8,9,3,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false]] 11 [11,11,10,10,10,9,8,8,8,8,0] [0,0,1,1,1,1,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N062

namespace EFLM36Bulk.D007N063
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T116.g944,[11,10,4,5,6,2,3,8,9,0,1,7,12]⟩,⟨EFLM36Tree.T125.g1012,[11,10,3,4,5,2,7,9,1,0,6,8,12]⟩,⟨EFLM36Tree.T117.g946,[11,10,4,5,6,2,3,9,0,7,8,1,12]⟩,⟨EFLM36Tree.T127.g1028,[11,10,3,4,5,1,7,0,6,8,9,2,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [11,11,11,10,10,8,8,8,8,8,0] [0,0,0,1,1,2,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N063

namespace EFLM36Bulk.D008N003
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T062.g510,[10,8,9,5,0,6,1,7,2,3,4,11,12]⟩,⟨EFLM36Tree.T064.g526,[10,8,9,4,5,6,1,7,2,3,0,11,12]⟩,⟨EFLM36Tree.T064.g526,[10,8,9,4,5,1,7,6,2,3,0,11,12]⟩,⟨EFLM36Tree.T065.g533,[10,8,9,3,4,5,6,7,2,0,1,11,12]⟩,⟨EFLM36Tree.T064.g522,[10,8,9,3,4,5,1,7,2,0,6,11,12]⟩,⟨EFLM36Tree.T065.g531,[10,8,9,2,3,4,5,7,1,0,6,11,12]⟩]
theorem done : Node [[true,false,true,true,true,true,true,false,false,false,false,false],[false,false,false,false,false,false,true,true,true,false,false]] 11 [16,10,10,10,10,10,9,9,9,0,0] [4,1,1,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N003

namespace EFLM36Bulk.D008N004
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T063.g514,[10,8,9,4,5,6,1,7,2,3,0,11,12]⟩,⟨EFLM36Tree.T063.g514,[10,8,9,4,5,1,7,6,2,3,0,11,12]⟩,⟨EFLM36Tree.T065.g530,[10,8,9,3,4,5,7,6,2,0,1,11,12]⟩,⟨EFLM36Tree.T065.g530,[10,8,9,3,4,5,6,7,2,0,1,11,12]⟩,⟨EFLM36Tree.T064.g525,[10,8,9,3,4,5,1,7,2,0,6,11,12]⟩,⟨EFLM36Tree.T059.g486,[10,8,9,4,5,6,0,1,2,3,7,11,12]⟩,⟨EFLM36Tree.T064.g523,[10,8,9,2,3,4,5,7,0,6,1,11,12]⟩,⟨EFLM36Tree.T065.g532,[10,8,9,2,3,4,5,7,1,0,6,11,12]⟩,⟨EFLM36Tree.T060.g491,[10,8,9,3,4,5,6,1,2,0,7,11,12]⟩,⟨EFLM36Tree.T060.g494,[10,8,9,2,3,4,5,6,0,1,7,11,12]⟩]
theorem done : Node [[true,false,true,true,true,true,true,false,false,false,false,false],[false,true,false,false,false,false,true,true,false,false,false]] 11 [16,11,10,10,10,10,9,9,8,0,0] [4,0,1,1,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N004

namespace EFLM36Bulk.D008N005
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T063.g517,[10,8,9,3,4,5,6,7,2,0,1,11,12]⟩,⟨EFLM36Tree.T063.g513,[10,8,9,3,4,5,1,7,2,0,6,11,12]⟩,⟨EFLM36Tree.T065.g529,[10,8,9,2,3,4,5,7,0,1,6,11,12]⟩,⟨EFLM36Tree.T064.g528,[10,8,9,2,3,4,5,6,0,1,7,11,12]⟩,⟨EFLM36Tree.T060.g488,[10,8,9,3,4,5,6,1,2,0,7,11,12]⟩,⟨EFLM36Tree.T060.g492,[10,8,9,2,3,4,5,6,0,1,7,11,12]⟩]
theorem done : Node [[true,false,true,true,true,true,true,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false]] 11 [16,11,11,10,10,10,9,8,8,0,0] [4,0,0,1,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N005

namespace EFLM36Bulk.D008N006
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T063.g516,[10,8,9,2,3,4,5,7,1,0,6,11,12]⟩,⟨EFLM36Tree.T060.g489,[10,8,9,2,3,4,5,6,0,1,7,11,12]⟩]
theorem done : Node [[true,false,true,true,true,true,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [16,11,11,11,10,10,8,8,8,0,0] [4,0,0,0,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N006

namespace EFLM36Bulk.D008N007
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,true,true,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false]] 11 [17,10,10,10,10,10,9,9,8,0,0] [3,1,1,1,1,1,1,1,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false],[true,false,false,false,false,true,false,true,false,false],[true,false,false,false,false,true,true,false,false,false],[true,true,false,false,false,false,false,true,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D008N008.done,EFLM36Bulk.D008N009.done,EFLM36Bulk.D008N010.done,EFLM36Bulk.D008N011.done,EFLM36Bulk.D008N012.done,EFLM36Bulk.D008N013.done,True.intro⟩
end EFLM36Bulk.D008N007

namespace EFLM36Bulk.D008N014
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T081.g657,[10,8,9,4,5,6,2,7,3,0,1,11,12]⟩,⟨EFLM36Tree.T081.g657,[10,8,9,4,5,2,7,6,3,0,1,11,12]⟩,⟨EFLM36Tree.T081.g657,[10,8,9,4,2,7,5,6,3,0,1,11,12]⟩,⟨EFLM36Tree.T080.g654,[10,8,9,4,1,6,2,7,3,0,5,11,12]⟩,⟨EFLM36Tree.T081.g664,[10,0,9,5,4,6,7,3,8,1,2,11,12]⟩,⟨EFLM36Tree.T081.g664,[10,0,9,5,4,6,3,7,8,1,2,11,12]⟩,⟨EFLM36Tree.T081.g663,[10,0,9,5,4,6,2,7,8,1,3,11,12]⟩,⟨EFLM36Tree.T081.g664,[10,0,9,5,4,3,6,7,8,1,2,11,12]⟩,⟨EFLM36Tree.T081.g661,[10,0,9,5,4,3,2,7,8,1,6,11,12]⟩,⟨EFLM36Tree.T081.g663,[10,0,9,5,4,2,7,6,8,1,3,11,12]⟩,⟨EFLM36Tree.T081.g661,[10,0,9,5,4,2,7,3,8,1,6,11,12]⟩,⟨EFLM36Tree.T066.g539,[10,7,9,2,5,3,4,6,1,0,8,11,12]⟩,⟨EFLM36Tree.T066.g539,[10,7,9,2,5,3,6,4,1,0,8,11,12]⟩,⟨EFLM36Tree.T065.g535,[10,7,9,2,5,4,0,6,1,3,8,11,12]⟩,⟨EFLM36Tree.T066.g539,[10,7,9,2,5,6,3,4,1,0,8,11,12]⟩,⟨EFLM36Tree.T065.g535,[10,7,9,2,5,0,6,4,1,3,8,11,12]⟩,⟨EFLM36Tree.T073.g599,[10,0,9,6,4,5,2,3,7,1,8,11,12]⟩,⟨EFLM36Tree.T067.g551,[10,7,9,2,4,5,3,6,1,0,8,11,12]⟩,⟨EFLM36Tree.T073.g598,[10,0,9,6,4,5,3,1,7,2,8,11,12]⟩,⟨EFLM36Tree.T067.g551,[10,7,9,2,4,5,6,3,1,0,8,11,12]⟩,⟨EFLM36Tree.T073.g598,[10,0,9,6,4,5,1,3,7,2,8,11,12]⟩,⟨EFLM36Tree.T067.g548,[10,7,9,2,4,5,0,6,1,3,8,11,12]⟩,⟨EFLM36Tree.T073.g595,[10,8,9,3,4,5,1,6,2,7,0,11,12]⟩,⟨EFLM36Tree.T074.g604,[10,0,9,6,3,4,5,2,7,8,1,11,12]⟩]
theorem done : Node [[true,false,true,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false]] 11 [17,11,10,10,10,10,9,8,8,0,0] [3,0,1,1,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N014
