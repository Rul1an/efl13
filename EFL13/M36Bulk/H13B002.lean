module
public import EFL13.M36Bulk.H12B003
public import EFL13.M36Bulk.H12B004
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T002
public import EFL13.M36Tree.T003
public import EFL13.M36Tree.T005
public import EFL13.M36Tree.T018
public import EFL13.M36Tree.T019
public import EFL13.M36Tree.T020
public import EFL13.M36Tree.T021
public import EFL13.M36Tree.T024
@[expose] public section

namespace EFLM36Bulk.D024N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [] 13 [6,6,6,6,6,0,0,0,0,0,0,0,0] [6,6,6,6,6,0,0,0,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D024N000

namespace EFLM36Bulk.D025N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [] 13 [8,2,2,2,2,2,2,2,2,2,2,2,0] [8,2,2,2,2,2,2,2,2,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[true,true,true,true,true,true,true,true,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D025N001.done,True.intro⟩
end EFLM36Bulk.D025N000

namespace EFLM36Bulk.D026N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [] 13 [8,4,2,2,2,2,2,2,2,2,2,0,0] [8,4,2,2,2,2,2,2,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,true,true,true,true,true,true,true,true,false,false,false],[true,true,true,true,true,true,true,true,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D026N001.done,EFLM36Bulk.D026N002.done,True.intro⟩
end EFLM36Bulk.D026N000

namespace EFLM36Bulk.D027N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T018.g158,[9,7,8,0,1,2,3,4,5,6,10,11,12]⟩,⟨EFLM36Tree.T019.g162,[9,7,8,1,2,3,4,5,0,6,10,11,12]⟩,⟨EFLM36Tree.T019.g165,[9,7,8,2,3,4,5,0,6,1,10,11,12]⟩,⟨EFLM36Tree.T020.g167,[9,8,7,4,5,1,2,3,6,0,10,11,12]⟩,⟨EFLM36Tree.T020.g167,[9,7,8,1,2,3,4,5,6,0,10,11,12]⟩,⟨EFLM36Tree.T024.g204,[9,7,8,3,4,0,5,1,6,2,10,11,12]⟩,⟨EFLM36Tree.T024.g205,[9,8,7,4,2,3,5,1,6,0,10,11,12]⟩,⟨EFLM36Tree.T024.g205,[9,8,7,4,2,3,1,6,5,0,10,11,12]⟩,⟨EFLM36Tree.T024.g205,[9,7,8,2,3,4,5,1,6,0,10,11,12]⟩,⟨EFLM36Tree.T024.g205,[9,7,8,2,3,4,1,6,5,0,10,11,12]⟩,⟨EFLM36Tree.T021.g177,[9,6,8,0,1,4,5,2,3,7,10,11,12]⟩]
theorem done : Node [] 13 [8,4,4,2,2,2,2,2,2,2,0,0,0] [8,4,4,2,2,2,2,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D027N000

namespace EFLM36Bulk.D028N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T003.g32,[8,6,0,7,1,2,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T003.g32,[8,0,6,7,5,1,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T005.g52,[8,6,7,0,2,3,4,1,5,9,10,11,12]⟩]
theorem done : Node [] 13 [8,4,4,4,2,2,2,2,2,0,0,0,0] [8,4,4,4,2,2,2,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D028N000

namespace EFLM36Bulk.D029N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [] 13 [8,4,4,4,4,2,2,2,0,0,0,0,0] [8,4,4,4,4,2,2,2,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D029N000

namespace EFLM36Bulk.D030N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [] 13 [8,4,4,4,4,4,2,0,0,0,0,0,0] [8,4,4,4,4,4,2,0,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D030N000

namespace EFLM36Bulk.D031N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T018.g156,[9,8,1,2,3,4,5,6,0,7,10,11,12]⟩,⟨EFLM36Tree.T019.g161,[9,8,2,3,4,5,6,1,7,0,10,11,12]⟩,⟨EFLM36Tree.T019.g161,[9,8,2,3,4,5,1,7,6,0,10,11,12]⟩,⟨EFLM36Tree.T018.g157,[9,8,2,3,4,5,6,0,1,7,10,11,12]⟩]
theorem done : Node [] 13 [8,6,2,2,2,2,2,2,2,2,0,0,0] [8,6,2,2,2,2,2,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D031N000

namespace EFLM36Bulk.D032N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T002.g27,[8,7,6,2,3,4,5,0,1,9,10,11,12]⟩]
theorem done : Node [] 13 [8,6,4,2,2,2,2,2,2,0,0,0,0] [8,6,4,2,2,2,2,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D032N000

namespace EFLM36Bulk.D033N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [] 13 [8,6,4,4,2,2,2,2,0,0,0,0,0] [8,6,4,4,2,2,2,2,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D033N000

namespace EFLM36Bulk.D034N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [] 13 [8,6,4,4,4,2,2,0,0,0,0,0,0] [8,6,4,4,4,2,2,0,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D034N000

namespace EFLM36Bulk.D035N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [] 13 [8,6,4,4,4,4,0,0,0,0,0,0,0] [8,6,4,4,4,4,0,0,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D035N000
