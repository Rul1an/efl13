module
public import EFL13.M36Bulk.H12B002
public import EFL13.M36Bulk.H12B003
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.R
public import EFL13.M36Tree.T000
@[expose] public section

namespace EFLM36Bulk.D012N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.R.g1,[6,0,3,4,5,1,2,7,8,9,10,11,12]⟩,⟨EFLM36Tree.R.g2,[6,0,3,2,4,5,1,7,8,9,10,11,12]⟩,⟨EFLM36Tree.R.g2,[6,0,2,4,3,5,1,7,8,9,10,11,12]⟩]
theorem done : Node [] 13 [6,4,4,4,4,4,4,0,0,0,0,0,0] [6,4,4,4,4,4,4,0,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D012N000

namespace EFLM36Bulk.D013N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [] 13 [6,6,2,2,2,2,2,2,2,2,2,0,0] [6,6,2,2,2,2,2,2,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,true,true,true,true,true,true,false,false,false,false,false],[true,true,true,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D013N001.done,EFLM36Bulk.D013N002.done,True.intro⟩
end EFLM36Bulk.D013N000

namespace EFLM36Bulk.D014N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [] 13 [6,6,4,2,2,2,2,2,2,2,0,0,0] [6,6,4,2,2,2,2,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,true,true,true,true,true,true,false,false,false,false],[false,true,true,true,true,true,true,false,false,false,false,false],[true,false,true,true,true,true,true,false,false,false,false,false],[true,true,true,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D014N001.done,EFLM36Bulk.D014N002.done,EFLM36Bulk.D014N003.done,EFLM36Bulk.D014N004.done,True.intro⟩
end EFLM36Bulk.D014N000

namespace EFLM36Bulk.D015N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [] 13 [6,6,4,4,2,2,2,2,2,0,0,0,0] [6,6,4,4,2,2,2,2,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,true,false,true,true,true,true,true,false,false,false,false],[false,true,true,true,true,true,true,false,false,false,false,false],[true,false,false,true,true,true,true,true,false,false,false,false],[true,true,false,true,true,true,true,false,false,false,false,false],[true,true,true,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D015N001.done,EFLM36Bulk.D015N002.done,EFLM36Bulk.D015N003.done,EFLM36Bulk.D015N004.done,EFLM36Bulk.D015N005.done,True.intro⟩
end EFLM36Bulk.D015N000

namespace EFLM36Bulk.D016N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.R.g3,[6,7,0,4,5,1,2,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g4,[6,7,0,4,5,2,3,1,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g4,[7,6,0,4,5,2,3,1,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g5,[6,7,5,0,4,3,1,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g5,[6,7,4,0,5,3,1,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g5,[6,7,0,5,4,3,1,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g5,[6,7,0,4,5,3,1,2,8,9,10,11,12]⟩,⟨EFLM36Tree.R.g10,[6,7,0,3,5,2,1,4,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g6,[6,7,0,4,1,2,3,5,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g6,[6,7,4,0,1,2,3,5,8,9,10,11,12]⟩]
theorem done : Node [] 13 [6,6,4,4,4,2,2,2,0,0,0,0,0] [6,6,4,4,4,2,2,2,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D016N000

namespace EFLM36Bulk.D017N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.R.g0,[5,6,0,3,4,1,2,7,8,9,10,11,12]⟩]
theorem done : Node [] 13 [6,6,4,4,4,4,2,0,0,0,0,0,0] [6,6,4,4,4,4,2,0,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D017N000

namespace EFLM36Bulk.D018N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.R.g28,[6,7,8,0,1,2,3,4,5,9,10,11,12]⟩]
theorem done : Node [] 13 [6,6,6,2,2,2,2,2,2,0,0,0,0] [6,6,6,2,2,2,2,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D018N000

namespace EFLM36Bulk.D019N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [] 13 [6,6,6,4,2,2,2,2,0,0,0,0,0] [6,6,6,4,2,2,2,2,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D019N000

namespace EFLM36Bulk.D020N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [] 13 [6,6,6,4,4,2,2,0,0,0,0,0,0] [6,6,6,4,4,2,2,0,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D020N000

namespace EFLM36Bulk.D021N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [] 13 [6,6,6,4,4,4,0,0,0,0,0,0,0] [6,6,6,4,4,4,0,0,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D021N000

namespace EFLM36Bulk.D022N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [] 13 [6,6,6,6,2,2,2,0,0,0,0,0,0] [6,6,6,6,2,2,2,0,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D022N000

namespace EFLM36Bulk.D023N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [] 13 [6,6,6,6,4,2,0,0,0,0,0,0,0] [6,6,6,6,4,2,0,0,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D023N000
