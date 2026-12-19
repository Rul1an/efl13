module
public import EFL13.M36Bulk.H11B018
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T002
public import EFL13.M36Tree.T003
public import EFL13.M36Tree.T004
public import EFL13.M36Tree.T005
public import EFL13.M36Tree.T006
public import EFL13.M36Tree.T019
public import EFL13.M36Tree.T020
public import EFL13.M36Tree.T021
public import EFL13.M36Tree.T022
public import EFL13.M36Tree.T023
public import EFL13.M36Tree.T024
public import EFL13.M36Tree.T025
public import EFL13.M36Tree.T058
public import EFL13.M36Tree.T061
@[expose] public section

namespace EFLM36Bulk.D013N002
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false]] 12 [13,5,5,5,5,5,4,4,4,4,0,0] [5,1,1,1,1,1,2,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[true,false,false,false,false,true,true,true,true,false,false],[true,true,false,false,false,true,true,true,false,false,false],[true,true,true,false,false,true,true,false,false,false,false],[true,true,true,true,false,true,false,false,false,false,false],[true,true,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D013N003.done,EFLM36Bulk.D013N004.done,EFLM36Bulk.D013N005.done,EFLM36Bulk.D013N006.done,EFLM36Bulk.D013N007.done,True.intro⟩
end EFLM36Bulk.D013N002

namespace EFLM36Bulk.D014N001
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T019.g159,[9,8,7,3,4,5,6,1,2,0,10,11,12]⟩]
theorem done : Node [[false,false,true,true,true,true,true,true,false,false,false,false]] 12 [12,8,5,5,5,5,5,5,4,0,0,0] [6,4,1,1,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D014N001

namespace EFLM36Bulk.D014N002
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T019.g159,[8,9,7,3,4,5,6,0,1,2,10,11,12]⟩,⟨EFLM36Tree.T019.g163,[9,8,7,3,4,5,0,6,1,2,10,11,12]⟩,⟨EFLM36Tree.T019.g164,[8,9,7,3,4,5,1,0,2,6,10,11,12]⟩,⟨EFLM36Tree.T019.g163,[8,9,7,3,4,5,1,2,0,6,10,11,12]⟩,⟨EFLM36Tree.T020.g171,[8,9,0,2,3,4,5,1,6,7,10,11,12]⟩,⟨EFLM36Tree.T020.g171,[9,8,0,2,3,4,5,6,1,7,10,11,12]⟩,⟨EFLM36Tree.T020.g170,[8,9,0,1,2,3,4,5,6,7,10,11,12]⟩]
theorem done : Node [[false,true,true,true,true,true,true,false,false,false,false,false]] 12 [12,9,5,5,5,5,5,4,4,0,0,0] [6,3,1,1,1,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D014N002

namespace EFLM36Bulk.D014N003
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T019.g160,[8,9,7,4,5,6,0,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T019.g166,[9,8,7,4,5,3,0,6,1,2,10,11,12]⟩,⟨EFLM36Tree.T020.g169,[9,8,7,4,5,2,3,6,1,0,10,11,12]⟩,⟨EFLM36Tree.T020.g168,[9,8,7,4,5,1,2,3,0,6,10,11,12]⟩,⟨EFLM36Tree.T020.g174,[9,8,7,3,4,5,2,6,1,0,10,11,12]⟩,⟨EFLM36Tree.T020.g173,[9,8,7,3,4,5,1,2,6,0,10,11,12]⟩,⟨EFLM36Tree.T020.g172,[8,9,7,2,3,4,5,1,0,6,10,11,12]⟩]
theorem done : Node [[true,false,true,true,true,true,true,false,false,false,false,false]] 12 [13,8,5,5,5,5,5,4,4,0,0,0] [5,4,1,1,1,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D014N003

namespace EFLM36Bulk.D014N004
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T020.g168,[8,9,7,4,5,0,6,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T020.g169,[8,9,7,4,5,1,0,2,3,6,10,11,12]⟩,⟨EFLM36Tree.T019.g166,[8,9,7,4,5,1,2,3,0,6,10,11,12]⟩,⟨EFLM36Tree.T020.g173,[8,9,7,3,4,5,6,1,2,0,10,11,12]⟩,⟨EFLM36Tree.T020.g174,[8,9,7,3,4,5,1,2,6,0,10,11,12]⟩,⟨EFLM36Tree.T020.g172,[9,8,7,2,3,4,5,1,0,6,10,11,12]⟩,⟨EFLM36Tree.T025.g207,[9,8,7,4,5,1,6,2,3,0,10,11,12]⟩,⟨EFLM36Tree.T025.g207,[9,8,7,4,1,6,5,2,3,0,10,11,12]⟩,⟨EFLM36Tree.T025.g208,[8,9,7,4,2,0,1,3,5,6,10,11,12]⟩,⟨EFLM36Tree.T024.g206,[8,9,7,4,2,0,5,3,1,6,10,11,12]⟩,⟨EFLM36Tree.T025.g207,[8,9,7,4,2,3,0,5,1,6,10,11,12]⟩,⟨EFLM36Tree.T025.g211,[8,9,0,3,4,2,1,5,6,7,10,11,12]⟩,⟨EFLM36Tree.T025.g211,[8,9,0,3,4,1,2,5,6,7,10,11,12]⟩,⟨EFLM36Tree.T025.g210,[9,8,0,3,4,1,6,5,2,7,10,11,12]⟩,⟨EFLM36Tree.T021.g179,[9,8,6,4,5,2,3,0,1,7,10,11,12]⟩,⟨EFLM36Tree.T025.g210,[8,9,0,3,4,5,2,1,6,7,10,11,12]⟩,⟨EFLM36Tree.T025.g211,[9,8,0,3,4,5,6,1,2,7,10,11,12]⟩,⟨EFLM36Tree.T021.g178,[8,9,6,4,5,0,2,1,3,7,10,11,12]⟩,⟨EFLM36Tree.T021.g179,[8,9,6,4,5,0,1,2,3,7,10,11,12]⟩,⟨EFLM36Tree.T022.g190,[8,9,0,3,4,5,1,2,6,7,10,11,12]⟩,⟨EFLM36Tree.T025.g209,[8,9,0,2,3,4,1,6,5,7,10,11,12]⟩,⟨EFLM36Tree.T022.g189,[8,9,6,3,4,5,2,1,0,7,10,11,12]⟩,⟨EFLM36Tree.T022.g189,[9,8,6,3,4,5,1,2,0,7,10,11,12]⟩,⟨EFLM36Tree.T023.g197,[8,9,0,2,3,4,5,6,7,1,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false]] 12 [13,9,5,5,5,5,4,4,4,0,0,0] [5,3,1,1,1,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D014N004

namespace EFLM36Bulk.D015N001
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[false,true,false,true,true,true,true,true,false,false,false,false]] 12 [12,9,8,5,5,5,5,5,0,0,0,0] [6,3,4,1,1,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D015N001

namespace EFLM36Bulk.D015N002
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T003.g30,[7,8,0,6,2,3,4,1,5,9,10,11,12]⟩,⟨EFLM36Tree.T003.g30,[7,8,6,0,2,3,4,1,5,9,10,11,12]⟩,⟨EFLM36Tree.T002.g29,[7,8,0,5,1,2,3,4,6,9,10,11,12]⟩]
theorem done : Node [[false,true,true,true,true,true,true,false,false,false,false,false]] 12 [12,9,9,5,5,5,5,4,0,0,0,0] [6,3,3,1,1,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D015N002

namespace EFLM36Bulk.D015N003
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,false,false,true,true,true,true,true,false,false,false,false]] 12 [13,8,8,5,5,5,5,5,0,0,0,0] [5,4,4,1,1,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D015N003

namespace EFLM36Bulk.D015N004
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T003.g33,[8,7,0,6,3,4,1,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T003.g34,[8,7,0,6,3,4,5,2,1,9,10,11,12]⟩,⟨EFLM36Tree.T003.g31,[7,8,0,6,2,3,4,1,5,9,10,11,12]⟩]
theorem done : Node [[true,true,false,true,true,true,true,false,false,false,false,false]] 12 [13,9,8,5,5,5,5,4,0,0,0,0] [5,3,4,1,1,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D015N004

namespace EFLM36Bulk.D015N005
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T003.g34,[7,8,0,6,3,4,1,5,2,9,10,11,12]⟩,⟨EFLM36Tree.T003.g33,[7,8,0,6,3,4,5,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T003.g31,[8,7,0,6,2,3,4,1,5,9,10,11,12]⟩,⟨EFLM36Tree.T003.g37,[7,8,6,5,4,0,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T003.g36,[7,8,5,6,4,0,2,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T003.g37,[7,8,5,6,4,0,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T005.g53,[8,7,6,0,3,1,5,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T006.g54,[7,8,0,6,3,2,1,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T006.g54,[7,8,6,0,3,2,1,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T005.g53,[7,8,6,0,3,2,4,1,5,9,10,11,12]⟩,⟨EFLM36Tree.T004.g38,[7,8,6,5,3,4,1,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T004.g38,[7,8,5,6,3,4,1,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T005.g51,[7,8,0,4,2,3,1,5,6,9,10,11,12]⟩,⟨EFLM36Tree.T004.g39,[7,8,0,5,3,4,2,1,6,9,10,11,12]⟩,⟨EFLM36Tree.T004.g39,[8,7,0,5,3,4,1,2,6,9,10,11,12]⟩,⟨EFLM36Tree.T004.g39,[7,8,5,0,3,4,2,1,6,9,10,11,12]⟩,⟨EFLM36Tree.T004.g39,[8,7,5,0,3,4,1,2,6,9,10,11,12]⟩,⟨EFLM36Tree.T004.g45,[7,8,0,1,2,3,4,5,6,9,10,11,12]⟩,⟨EFLM36Tree.T004.g44,[7,8,5,0,2,3,4,1,6,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false]] 12 [13,9,9,5,5,5,4,4,0,0,0,0] [5,3,3,1,1,1,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D015N005

namespace EFLM36Bulk.D025N001
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false]] 12 [5,5,5,5,5,5,5,5,4,4,4,0] [1,1,1,1,1,1,1,1,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D025N002.done,EFLM36Bulk.D025N027.done,True.intro⟩
end EFLM36Bulk.D025N001

namespace EFLM36Bulk.D026N001
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T061.g501,[10,9,3,4,5,6,1,7,2,8,0,11,12]⟩,⟨EFLM36Tree.T061.g501,[10,9,3,4,5,1,7,6,2,8,0,11,12]⟩,⟨EFLM36Tree.T061.g501,[10,9,3,4,5,1,7,2,8,6,0,11,12]⟩,⟨EFLM36Tree.T058.g473,[10,9,3,4,5,6,1,2,0,7,8,11,12]⟩,⟨EFLM36Tree.T058.g473,[10,9,3,4,5,6,1,0,7,2,8,11,12]⟩,⟨EFLM36Tree.T058.g473,[10,9,3,4,5,6,0,7,1,2,8,11,12]⟩]
theorem done : Node [[false,true,true,true,true,true,true,true,true,false,false,false]] 12 [8,5,5,5,5,5,5,5,5,4,0,0] [4,1,1,1,1,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D026N001
