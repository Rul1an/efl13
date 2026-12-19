module
public import EFL13.M36Bulk.H10B051
public import EFL13.M36Bulk.H10B052
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T001
public import EFL13.M36Tree.T002
public import EFL13.M36Tree.T137
@[expose] public section

namespace EFLM36Bulk.D004N141
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,19,19,16,8,8,8,0,0,0,0] [2,2,2,4,2,2,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D004N142.done,EFLM36Bulk.D004N143.done,EFLM36Bulk.D004N144.done,EFLM36Bulk.D004N145.done,EFLM36Bulk.D004N146.done,True.intro⟩
end EFLM36Bulk.D004N141

namespace EFLM36Bulk.D005N003
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T001.g15,[5,1,2,0,3,6,7,4,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g24,[7,4,5,1,3,0,6,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g15,[5,1,0,3,2,6,7,4,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g21,[7,0,1,5,2,4,6,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g24,[7,4,3,1,5,6,0,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g14,[5,0,1,4,2,7,6,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g21,[7,0,5,1,2,4,6,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g24,[7,4,1,5,3,6,0,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g24,[7,4,1,3,5,6,0,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g14,[5,0,4,1,2,7,6,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g25,[6,1,0,2,4,5,7,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g25,[6,1,2,0,4,7,5,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g25,[6,1,2,4,0,7,5,3,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false]] 11 [18,18,18,17,17,9,0,0,0,0,0] [3,3,3,3,3,1,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D005N003

namespace EFLM36Bulk.D005N004
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T002.g25,[7,1,5,2,4,6,0,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g23,[7,4,0,5,1,6,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g23,[7,4,0,1,5,6,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g21,[1,5,7,4,6,2,0,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g24,[7,5,1,3,4,0,6,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g22,[0,3,6,4,7,5,2,1,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g24,[1,5,7,3,6,0,4,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g23,[6,4,0,3,1,7,5,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g21,[4,0,6,1,2,7,5,3,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false]] 11 [19,18,18,17,16,9,0,0,0,0,0] [2,3,3,3,4,1,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D005N004

namespace EFLM36Bulk.D005N005
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T002.g23,[7,0,4,5,1,6,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g23,[7,0,4,1,5,6,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g21,[1,7,5,4,6,2,0,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g15,[5,0,3,1,2,6,7,4,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g25,[7,2,4,1,5,6,0,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g21,[1,4,6,5,7,2,0,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g21,[1,4,6,7,5,2,0,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g21,[7,1,5,2,0,4,6,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g23,[0,7,4,6,3,1,5,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g24,[7,3,1,5,4,6,0,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g14,[5,1,4,2,0,7,6,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g23,[0,3,6,4,7,1,5,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g23,[6,1,3,0,4,5,7,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g24,[1,6,3,7,5,0,4,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g24,[3,7,1,6,0,5,4,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g22,[0,7,4,6,3,2,5,1,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g21,[4,1,6,0,2,7,5,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g21,[4,1,6,2,0,7,5,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g15,[0,5,3,6,7,1,2,4,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g25,[2,7,4,6,0,1,5,3,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [19,18,18,17,17,8,0,0,0,0,0] [2,3,3,3,3,2,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D005N005

namespace EFLM36Bulk.D005N006
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T002.g21,[7,5,1,2,0,4,6,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g23,[0,4,7,6,3,1,5,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g23,[0,4,6,7,3,1,5,2,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false]] 11 [19,19,18,16,16,9,0,0,0,0,0] [2,2,3,4,4,1,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D005N006

namespace EFLM36Bulk.D005N007
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [19,19,18,17,16,8,0,0,0,0,0] [2,2,3,3,4,2,0,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D005N008.done,EFLM36Bulk.D005N009.done,EFLM36Bulk.D005N010.done,EFLM36Bulk.D005N011.done,EFLM36Bulk.D005N012.done,EFLM36Bulk.D005N013.done,EFLM36Bulk.D005N014.done,EFLM36Bulk.D005N015.done,EFLM36Bulk.D005N016.done,EFLM36Bulk.D005N017.done,True.intro⟩
end EFLM36Bulk.D005N007

namespace EFLM36Bulk.D005N018
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T002.g21,[4,6,0,1,2,7,5,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g21,[4,6,1,0,2,7,5,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g21,[4,6,1,2,0,7,5,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g15,[0,3,5,6,7,1,2,4,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g25,[2,4,7,6,0,1,5,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g25,[2,4,6,0,7,1,5,3,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,19,19,16,16,8,0,0,0,0,0] [2,2,2,4,4,2,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D005N018

namespace EFLM36Bulk.D006N002
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false]] 11 [10,10,10,10,10,9,8,8,8,8,8] [1,1,1,1,1,1,2,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D006N003.done,EFLM36Bulk.D006N025.done,EFLM36Bulk.D006N028.done,True.intro⟩
end EFLM36Bulk.D006N002

namespace EFLM36Bulk.D006N033
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false]] 11 [11,10,10,10,10,8,8,8,8,8,8] [0,1,1,1,1,2,2,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D006N034.done,True.intro⟩
end EFLM36Bulk.D006N033

namespace EFLM36Bulk.D007N002
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T137.g1107,[11,10,5,6,7,8,4,9,0,1,2,3,12]⟩,⟨EFLM36Tree.T137.g1107,[11,10,5,6,7,4,9,8,0,1,2,3,12]⟩,⟨EFLM36Tree.T137.g1107,[11,10,5,6,4,9,7,8,0,1,2,3,12]⟩,⟨EFLM36Tree.T137.g1106,[11,10,6,7,3,8,4,9,1,2,0,5,12]⟩,⟨EFLM36Tree.T137.g1107,[11,10,5,4,9,6,7,8,0,1,2,3,12]⟩,⟨EFLM36Tree.T137.g1106,[11,10,6,3,8,7,4,9,1,2,0,5,12]⟩,⟨EFLM36Tree.T137.g1106,[11,10,6,3,8,4,9,7,1,2,0,5,12]⟩,⟨EFLM36Tree.T137.g1107,[11,10,4,9,5,6,7,8,0,1,2,3,12]⟩,⟨EFLM36Tree.T137.g1106,[11,10,3,8,6,7,4,9,1,2,0,5,12]⟩,⟨EFLM36Tree.T137.g1106,[11,10,3,8,6,4,9,7,1,2,0,5,12]⟩,⟨EFLM36Tree.T137.g1106,[11,10,3,8,4,9,6,7,1,2,0,5,12]⟩,⟨EFLM36Tree.T137.g1105,[11,10,2,7,3,8,4,9,0,5,1,6,12]⟩]
theorem done : Node [[false,true,true,true,true,true,true,false,false,false,false,false],[false,false,false,false,false,false,true,true,true,true,false]] 11 [10,10,10,10,10,10,9,9,9,9,0] [1,1,1,1,1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N002

namespace EFLM36Bulk.D007N003
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,true,true,true,false,false]] 11 [11,10,10,10,10,10,9,9,9,8,0] [0,1,1,1,1,1,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N004.done,True.intro⟩
end EFLM36Bulk.D007N003

namespace EFLM36Bulk.D007N008
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false]] 11 [11,11,10,10,10,10,9,9,8,8,0] [0,0,1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N009.done,True.intro⟩
end EFLM36Bulk.D007N008
