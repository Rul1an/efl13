module
public import EFL13.M36Bulk.H09B031
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T066
public import EFL13.M36Tree.T067
public import EFL13.M36Tree.T068
public import EFL13.M36Tree.T073
public import EFL13.M36Tree.T074
public import EFL13.M36Tree.T082
public import EFL13.M36Tree.T083
public import EFL13.M36Tree.T084
public import EFL13.M36Tree.T107
@[expose] public section

namespace EFLM36Bulk.D008N023
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T066.g543,[10,9,8,4,5,1,2,3,0,6,7,11,12]⟩,⟨EFLM36Tree.T067.g546,[10,9,8,4,5,2,6,3,0,1,7,11,12]⟩,⟨EFLM36Tree.T067.g546,[10,9,8,4,5,6,2,3,0,1,7,11,12]⟩,⟨EFLM36Tree.T066.g542,[10,9,8,4,5,0,6,3,1,2,7,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[true,true,false,false,true,false,false,false,false,false]] 10 [21,21,20,20,19,18,18,16,0,0] [0,0,1,1,0,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N023

namespace EFLM36Bulk.D008N024
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T067.g545,[10,9,8,3,4,5,2,1,0,6,7,11,12]⟩,⟨EFLM36Tree.T067.g545,[10,9,8,3,4,5,2,0,6,1,7,11,12]⟩,⟨EFLM36Tree.T067.g547,[10,9,8,3,4,5,6,0,1,2,7,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [21,21,21,20,18,18,18,16,0,0] [0,0,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N024

namespace EFLM36Bulk.D008N026
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T083.g673,[10,8,9,4,6,7,5,3,0,1,2,11,12]⟩,⟨EFLM36Tree.T083.g673,[10,8,9,4,6,5,7,3,0,1,2,11,12]⟩,⟨EFLM36Tree.T082.g669,[10,8,9,4,6,2,7,3,0,1,5,11,12]⟩,⟨EFLM36Tree.T083.g673,[10,8,9,4,5,6,7,3,0,1,2,11,12]⟩,⟨EFLM36Tree.T082.g668,[10,8,9,4,5,2,7,3,0,1,6,11,12]⟩,⟨EFLM36Tree.T082.g669,[10,8,9,4,2,7,6,3,0,1,5,11,12]⟩,⟨EFLM36Tree.T082.g668,[10,8,9,4,2,7,5,3,0,1,6,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,false,false,false,true,false,true,true,false,false]] 10 [22,20,20,20,19,18,17,17,0,0] [0,1,1,1,0,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N026

namespace EFLM36Bulk.D008N027
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T066.g544,[10,8,9,5,1,2,6,3,4,0,7,11,12]⟩,⟨EFLM36Tree.T066.g544,[10,8,9,5,1,6,2,3,4,0,7,11,12]⟩,⟨EFLM36Tree.T066.g541,[10,8,9,5,2,0,6,3,4,1,7,11,12]⟩,⟨EFLM36Tree.T066.g544,[10,8,9,5,6,1,2,3,4,0,7,11,12]⟩,⟨EFLM36Tree.T066.g541,[10,8,9,5,0,6,2,3,4,1,7,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,false,false,false,true,true,true,false,false,false]] 10 [22,20,20,20,19,19,17,16,0,0] [0,1,1,1,0,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N027

namespace EFLM36Bulk.D008N028
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T083.g675,[10,9,8,4,3,5,6,2,7,0,1,11,12]⟩,⟨EFLM36Tree.T083.g676,[10,8,9,3,4,7,6,1,0,2,5,11,12]⟩,⟨EFLM36Tree.T083.g676,[10,8,9,3,4,6,7,1,0,2,5,11,12]⟩,⟨EFLM36Tree.T083.g675,[10,8,9,3,4,5,6,0,1,2,7,11,12]⟩,⟨EFLM36Tree.T083.g674,[10,8,9,3,4,2,7,0,1,5,6,11,12]⟩,⟨EFLM36Tree.T082.g665,[10,8,9,3,4,2,7,0,5,1,6,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,false,false,false,false,true,true,false,false]] 10 [22,21,20,20,18,18,17,17,0,0] [0,0,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N028

namespace EFLM36Bulk.D008N029
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T068.g558,[10,8,9,4,5,1,2,3,0,6,7,11,12]⟩,⟨EFLM36Tree.T068.g555,[10,8,9,4,5,2,6,3,1,0,7,11,12]⟩,⟨EFLM36Tree.T068.g555,[10,9,8,5,4,2,6,3,0,1,7,11,12]⟩,⟨EFLM36Tree.T068.g555,[10,8,9,4,5,6,2,3,1,0,7,11,12]⟩,⟨EFLM36Tree.T068.g555,[10,9,8,5,4,6,2,3,0,1,7,11,12]⟩,⟨EFLM36Tree.T068.g553,[10,8,9,4,5,0,6,3,1,2,7,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,false,false,true,false,true,false,false,false]] 10 [22,21,20,20,19,18,17,16,0,0] [0,0,1,1,0,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N029

namespace EFLM36Bulk.D008N030
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T073.g600,[10,8,9,4,5,1,6,2,3,7,0,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,false,false,true,true,false,false,false,false]] 10 [22,21,20,20,19,19,16,16,0,0] [0,0,1,1,0,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N030

namespace EFLM36Bulk.D008N031
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T068.g559,[10,9,8,5,3,4,2,1,6,0,7,11,12]⟩,⟨EFLM36Tree.T068.g559,[10,9,8,5,3,4,2,6,1,0,7,11,12]⟩,⟨EFLM36Tree.T068.g554,[10,9,8,5,3,4,2,0,6,1,7,11,12]⟩,⟨EFLM36Tree.T068.g560,[10,9,8,5,3,4,6,1,2,0,7,11,12]⟩,⟨EFLM36Tree.T068.g556,[10,9,8,5,3,4,6,0,2,1,7,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,true,false,false,false,true,false,false,false]] 10 [22,21,21,20,18,18,17,16,0,0] [0,0,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N031

namespace EFLM36Bulk.D008N032
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T074.g602,[10,9,8,5,3,4,6,2,1,0,7,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,true,false,true,false,false,false,false,false]] 10 [22,21,21,20,19,18,16,16,0,0] [0,0,0,1,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N032

namespace EFLM36Bulk.D008N033
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T074.g601,[10,9,8,5,2,3,4,1,6,7,0,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false]] 10 [22,21,21,21,18,18,16,16,0,0] [0,0,0,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N033

namespace EFLM36Bulk.D008N037
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T084.g685,[10,9,2,3,4,5,6,0,1,7,8,11,12]⟩,⟨EFLM36Tree.T084.g682,[10,9,2,3,4,1,6,0,5,7,8,11,12]⟩,⟨EFLM36Tree.T084.g685,[10,9,2,3,5,4,6,0,1,7,8,11,12]⟩,⟨EFLM36Tree.T084.g685,[10,9,2,3,5,6,4,0,1,7,8,11,12]⟩,⟨EFLM36Tree.T084.g683,[10,9,2,4,5,1,6,0,3,8,7,11,12]⟩,⟨EFLM36Tree.T084.g682,[10,9,2,3,1,6,4,0,5,7,8,11,12]⟩,⟨EFLM36Tree.T084.g683,[10,9,2,4,1,6,5,0,3,8,7,11,12]⟩,⟨EFLM36Tree.T084.g685,[10,9,2,5,3,4,6,0,1,7,8,11,12]⟩,⟨EFLM36Tree.T084.g685,[10,9,2,5,3,6,4,0,1,7,8,11,12]⟩,⟨EFLM36Tree.T084.g683,[10,9,2,5,4,1,6,0,3,8,7,11,12]⟩,⟨EFLM36Tree.T084.g685,[10,9,2,5,6,3,4,0,1,7,8,11,12]⟩,⟨EFLM36Tree.T084.g682,[10,2,9,3,4,1,6,7,8,0,5,11,12]⟩,⟨EFLM36Tree.T084.g683,[10,9,2,5,1,6,4,0,3,8,7,11,12]⟩,⟨EFLM36Tree.T084.g682,[10,2,9,3,1,6,4,7,8,0,5,11,12]⟩,⟨EFLM36Tree.T084.g682,[10,9,2,1,6,3,4,0,5,7,8,11,12]⟩,⟨EFLM36Tree.T084.g683,[10,9,2,1,6,4,5,0,3,8,7,11,12]⟩,⟨EFLM36Tree.T084.g683,[10,9,2,1,6,5,4,0,3,8,7,11,12]⟩,⟨EFLM36Tree.T084.g682,[10,2,9,1,6,3,4,7,8,0,5,11,12]⟩,⟨EFLM36Tree.T083.g678,[10,9,2,0,5,1,6,3,4,7,8,11,12]⟩,⟨EFLM36Tree.T107.g867,[10,9,0,2,6,3,7,1,5,4,8,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,false,true,true,false,false]] 10 [20,20,20,20,18,18,17,17,0,0] [1,1,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N037

namespace EFLM36Bulk.D008N038
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,true,false,true,false,false,false]] 10 [20,20,20,20,19,18,17,16,0,0] [1,1,1,1,0,1,1,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D008N039.done,EFLM36Bulk.D008N040.done,EFLM36Bulk.D008N041.done,EFLM36Bulk.D008N042.done,True.intro⟩
end EFLM36Bulk.D008N038
