module
public import EFL13.M36Bulk.H09B030
public import EFL13.M36Bulk.H09B031
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T065
public import EFL13.M36Tree.T066
public import EFL13.M36Tree.T067
public import EFL13.M36Tree.T068
public import EFL13.M36Tree.T073
public import EFL13.M36Tree.T074
public import EFL13.M36Tree.T080
public import EFL13.M36Tree.T081
public import EFL13.M36Tree.T082
public import EFL13.M36Tree.T083
@[expose] public section

namespace EFLM36Bulk.D007N049
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false]] 10 [20,20,20,20,18,18,16,16,16,0] [1,1,1,1,1,1,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N050.done,EFLM36Bulk.D007N060.done,EFLM36Bulk.D007N061.done,True.intro⟩
end EFLM36Bulk.D007N049

namespace EFLM36Bulk.D008N008
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T080.g655,[10,8,9,5,1,6,2,7,3,4,0,11,12]⟩,⟨EFLM36Tree.T080.g655,[10,8,9,1,6,5,2,7,3,4,0,11,12]⟩,⟨EFLM36Tree.T080.g655,[10,8,9,1,6,2,7,5,3,4,0,11,12]⟩]
theorem done : Node [[true,false,true,true,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,true,true,true,false,false]] 10 [20,20,20,20,20,19,19,17,0,0] [1,1,1,1,1,0,0,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N008

namespace EFLM36Bulk.D008N009
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T081.g662,[10,0,9,4,6,3,2,7,5,8,1,11,12]⟩,⟨EFLM36Tree.T081.g662,[10,0,9,4,6,2,7,3,5,8,1,11,12]⟩,⟨EFLM36Tree.T081.g662,[10,0,9,4,3,6,2,7,5,8,1,11,12]⟩,⟨EFLM36Tree.T081.g662,[10,0,9,4,3,2,7,6,5,8,1,11,12]⟩,⟨EFLM36Tree.T081.g662,[10,0,9,4,2,7,6,3,5,8,1,11,12]⟩,⟨EFLM36Tree.T081.g662,[10,0,9,4,2,7,3,6,5,8,1,11,12]⟩,⟨EFLM36Tree.T081.g660,[10,0,9,4,1,6,2,7,5,8,3,11,12]⟩]
theorem done : Node [[true,false,true,true,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false],[true,false,false,false,false,true,false,true,false,false]] 10 [21,20,20,20,20,19,18,17,0,0] [0,1,1,1,1,0,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N009

namespace EFLM36Bulk.D008N010
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T065.g536,[10,7,9,5,3,4,0,6,1,2,8,11,12]⟩,⟨EFLM36Tree.T065.g536,[10,7,9,5,3,0,6,4,1,2,8,11,12]⟩,⟨EFLM36Tree.T065.g536,[10,7,9,5,0,6,3,4,1,2,8,11,12]⟩]
theorem done : Node [[true,false,true,true,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false],[true,false,false,false,false,true,true,false,false,false]] 10 [21,20,20,20,20,19,19,16,0,0] [0,1,1,1,1,0,0,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N010

namespace EFLM36Bulk.D008N011
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T067.g552,[10,1,9,4,5,6,2,3,7,8,0,11,12]⟩,⟨EFLM36Tree.T081.g659,[10,0,9,3,4,6,2,7,5,8,1,11,12]⟩,⟨EFLM36Tree.T067.g552,[10,1,9,4,5,2,6,3,7,8,0,11,12]⟩,⟨EFLM36Tree.T067.g552,[10,1,9,4,5,2,3,6,7,8,0,11,12]⟩,⟨EFLM36Tree.T067.g550,[10,1,9,4,5,3,0,6,8,7,2,11,12]⟩,⟨EFLM36Tree.T081.g659,[10,0,9,3,4,2,7,6,5,8,1,11,12]⟩,⟨EFLM36Tree.T067.g550,[10,1,9,4,5,0,6,3,8,7,2,11,12]⟩]
theorem done : Node [[true,false,true,true,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false],[true,true,false,false,false,false,false,true,false,false]] 10 [21,21,20,20,20,18,18,17,0,0] [0,0,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N011

namespace EFLM36Bulk.D008N012
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T073.g597,[10,0,9,4,5,2,3,1,6,7,8,11,12]⟩,⟨EFLM36Tree.T073.g597,[10,0,9,4,5,2,1,3,6,7,8,11,12]⟩,⟨EFLM36Tree.T067.g549,[10,7,9,4,5,3,0,6,2,1,8,11,12]⟩,⟨EFLM36Tree.T073.g597,[10,0,9,4,5,1,2,3,6,7,8,11,12]⟩,⟨EFLM36Tree.T067.g549,[10,7,9,4,5,0,6,3,2,1,8,11,12]⟩]
theorem done : Node [[true,false,true,true,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false],[true,true,false,false,false,true,false,false,false,false]] 10 [21,21,20,20,20,19,18,16,0,0] [0,0,1,1,1,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N012

namespace EFLM36Bulk.D008N013
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T073.g593,[10,0,9,3,4,5,1,2,6,7,8,11,12]⟩,⟨EFLM36Tree.T074.g603,[10,1,9,3,4,5,6,2,8,7,0,11,12]⟩,⟨EFLM36Tree.T074.g603,[10,1,9,3,4,5,2,6,8,7,0,11,12]⟩,⟨EFLM36Tree.T068.g557,[10,1,9,3,4,5,0,6,7,8,2,11,12]⟩]
theorem done : Node [[true,false,true,true,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [21,21,21,20,20,18,18,16,0,0] [0,0,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N013

namespace EFLM36Bulk.D008N018
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T082.g670,[10,8,9,6,5,2,7,3,4,0,1,11,12]⟩,⟨EFLM36Tree.T082.g670,[10,8,9,6,2,7,5,3,4,0,1,11,12]⟩,⟨EFLM36Tree.T082.g670,[10,8,9,5,6,2,7,3,4,0,1,11,12]⟩,⟨EFLM36Tree.T082.g670,[10,8,9,5,2,7,6,3,4,0,1,11,12]⟩,⟨EFLM36Tree.T082.g670,[10,8,9,2,7,6,5,3,4,0,1,11,12]⟩,⟨EFLM36Tree.T082.g670,[10,8,9,2,7,5,6,3,4,0,1,11,12]⟩,⟨EFLM36Tree.T082.g666,[10,8,9,1,6,2,7,3,4,0,5,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,true,true,false,true,false,false]] 10 [20,20,20,20,19,19,18,17,0,0] [1,1,1,1,0,0,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N018

namespace EFLM36Bulk.D008N019
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T066.g540,[10,8,9,1,2,0,6,3,4,5,7,11,12]⟩,⟨EFLM36Tree.T066.g540,[10,8,9,1,0,6,2,3,4,5,7,11,12]⟩,⟨EFLM36Tree.T066.g540,[10,8,9,0,6,1,2,3,4,5,7,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,true,true,true,false,false,false]] 10 [20,20,20,20,19,19,19,16,0,0] [1,1,1,1,0,0,0,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N019

namespace EFLM36Bulk.D008N020
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T083.g673,[10,9,8,4,5,6,7,3,1,2,0,11,12]⟩,⟨EFLM36Tree.T082.g668,[10,9,8,4,5,2,7,3,1,6,0,11,12]⟩,⟨EFLM36Tree.T083.g673,[10,9,8,4,6,5,7,3,1,2,0,11,12]⟩,⟨EFLM36Tree.T083.g673,[10,9,8,4,6,7,5,3,1,2,0,11,12]⟩,⟨EFLM36Tree.T082.g669,[10,9,8,4,6,2,7,3,1,5,0,11,12]⟩,⟨EFLM36Tree.T082.g668,[10,9,8,4,2,7,5,3,1,6,0,11,12]⟩,⟨EFLM36Tree.T082.g669,[10,9,8,4,2,7,6,3,1,5,0,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[true,false,false,false,true,false,false,true,false,false]] 10 [21,20,20,20,19,18,18,17,0,0] [0,1,1,1,0,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N020

namespace EFLM36Bulk.D008N021
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T066.g544,[10,9,8,5,1,2,6,3,4,0,7,11,12]⟩,⟨EFLM36Tree.T066.g544,[10,9,8,5,1,6,2,3,4,0,7,11,12]⟩,⟨EFLM36Tree.T066.g541,[10,9,8,5,2,0,6,3,4,1,7,11,12]⟩,⟨EFLM36Tree.T066.g544,[10,9,8,5,6,1,2,3,4,0,7,11,12]⟩,⟨EFLM36Tree.T066.g541,[10,9,8,5,0,6,2,3,4,1,7,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[true,false,false,false,true,true,false,false,false,false]] 10 [21,20,20,20,19,19,18,16,0,0] [0,1,1,1,0,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N021

namespace EFLM36Bulk.D008N022
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T082.g671,[10,9,8,3,4,5,7,2,1,6,0,11,12]⟩,⟨EFLM36Tree.T082.g671,[10,9,8,3,4,7,5,2,1,6,0,11,12]⟩,⟨EFLM36Tree.T082.g672,[10,9,8,3,4,6,7,1,2,5,0,11,12]⟩,⟨EFLM36Tree.T082.g667,[10,9,8,3,4,2,7,5,1,6,0,11,12]⟩,⟨EFLM36Tree.T082.g667,[10,9,8,3,4,2,7,1,6,5,0,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[true,true,false,false,false,false,false,true,false,false]] 10 [21,21,20,20,18,18,18,17,0,0] [0,0,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N022
