module
public import EFL13.M36Bulk.H10B059
public import EFL13.M36Bulk.H10B060
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.R
public import EFL13.M36Tree.T000
public import EFL13.M36Tree.T001
public import EFL13.M36Tree.T059
public import EFL13.M36Tree.T060
public import EFL13.M36Tree.T061
public import EFL13.M36Tree.T062
public import EFL13.M36Tree.T063
public import EFL13.M36Tree.T064
public import EFL13.M36Tree.T080
@[expose] public section

namespace EFLM36Bulk.D011N004
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T001.g19,[7,0,5,4,1,6,2,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g20,[7,5,0,1,4,6,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g19,[7,0,4,5,1,6,2,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g20,[7,5,1,0,4,6,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g9,[7,4,0,1,5,6,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g9,[7,4,0,1,6,5,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g13,[7,6,1,2,4,5,3,0,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g20,[7,6,1,4,5,0,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g20,[7,6,4,1,0,5,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g18,[7,0,4,5,1,6,2,3,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false]] 11 [19,19,18,18,10,9,0,0,0,0,0] [2,2,3,3,1,1,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D011N004

namespace EFLM36Bulk.D011N005
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T001.g20,[7,0,5,4,1,6,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g20,[7,0,4,5,1,6,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g9,[7,6,0,1,4,5,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g19,[7,6,4,1,0,5,2,3,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false]] 11 [19,19,18,18,11,8,0,0,0,0,0] [2,2,3,3,0,2,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D011N005

namespace EFLM36Bulk.D011N006
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,19,19,18,10,8,0,0,0,0,0] [2,2,2,3,1,2,0,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D011N007.done,EFLM36Bulk.D011N008.done,EFLM36Bulk.D011N009.done,EFLM36Bulk.D011N010.done,EFLM36Bulk.D011N011.done,EFLM36Bulk.D011N012.done,EFLM36Bulk.D011N013.done,True.intro⟩
end EFLM36Bulk.D011N006

namespace EFLM36Bulk.D013N003
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T080.g653,[9,10,4,0,1,2,3,5,6,7,8,11,12]⟩,⟨EFLM36Tree.T080.g652,[9,10,4,1,2,0,5,6,7,3,8,11,12]⟩,⟨EFLM36Tree.T080.g652,[9,10,4,1,0,5,2,6,7,3,8,11,12]⟩,⟨EFLM36Tree.T080.g652,[9,10,4,0,5,1,2,6,7,3,8,11,12]⟩,⟨EFLM36Tree.T080.g651,[9,10,4,0,5,1,6,2,7,3,8,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,true,false,false]] 11 [11,10,10,10,10,9,9,9,9,0,0] [0,1,1,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D013N003

namespace EFLM36Bulk.D013N004
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T062.g507,[9,10,4,5,2,3,0,6,1,7,8,11,12]⟩,⟨EFLM36Tree.T062.g507,[9,10,4,5,2,0,3,6,1,7,8,11,12]⟩,⟨EFLM36Tree.T062.g508,[9,10,4,5,2,0,1,6,7,3,8,11,12]⟩,⟨EFLM36Tree.T062.g506,[9,10,4,5,2,0,6,3,1,7,8,11,12]⟩,⟨EFLM36Tree.T062.g506,[9,10,4,5,2,0,6,1,7,3,8,11,12]⟩,⟨EFLM36Tree.T062.g507,[9,10,4,5,0,2,3,6,1,7,8,11,12]⟩,⟨EFLM36Tree.T062.g508,[9,10,4,5,0,2,1,6,7,3,8,11,12]⟩,⟨EFLM36Tree.T062.g508,[9,10,4,5,0,1,2,6,7,3,8,11,12]⟩,⟨EFLM36Tree.T062.g507,[10,9,4,5,6,1,7,0,2,3,8,11,12]⟩,⟨EFLM36Tree.T062.g506,[9,10,4,5,0,6,2,3,1,7,8,11,12]⟩,⟨EFLM36Tree.T062.g506,[9,10,4,5,0,6,2,1,7,3,8,11,12]⟩,⟨EFLM36Tree.T062.g507,[10,9,4,5,1,7,6,0,2,3,8,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,true,true,false,false,false]] 11 [11,11,10,10,10,9,9,9,8,0,0] [0,0,1,1,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D013N004

namespace EFLM36Bulk.D013N005
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T059.g483,[9,10,4,5,6,0,2,3,1,7,8,11,12]⟩,⟨EFLM36Tree.T059.g483,[9,10,4,5,6,0,2,1,3,7,8,11,12]⟩,⟨EFLM36Tree.T063.g520,[9,10,3,4,5,6,2,1,7,0,8,11,12]⟩,⟨EFLM36Tree.T059.g484,[9,10,4,5,6,0,1,2,3,7,8,11,12]⟩,⟨EFLM36Tree.T064.g521,[9,10,3,4,5,2,1,7,6,8,0,11,12]⟩,⟨EFLM36Tree.T064.g521,[9,10,3,4,5,1,2,7,6,8,0,11,12]⟩,⟨EFLM36Tree.T063.g520,[10,9,3,4,5,1,7,6,2,0,8,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,true,true,false,false,false,false]] 11 [11,11,11,10,10,9,9,8,8,0,0] [0,0,0,1,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D013N005

namespace EFLM36Bulk.D013N006
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T060.g490,[9,10,3,4,5,6,1,2,7,8,0,11,12]⟩,⟨EFLM36Tree.T063.g518,[9,10,2,3,4,5,1,7,0,6,8,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,true,false,true,false,false,false,false,false]] 11 [11,11,11,11,10,9,8,8,8,0,0] [0,0,0,0,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D013N006

namespace EFLM36Bulk.D013N007
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.R.g493,[9,10,2,3,4,5,6,0,7,8,1,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,true,true,false,false,false,false,false,false]] 11 [11,11,11,11,11,8,8,8,8,0,0] [0,0,0,0,0,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D013N007

namespace EFLM36Bulk.D025N002
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false]] 11 [10,10,10,10,10,10,10,9,8,8,0] [1,1,1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D025N003.done,EFLM36Bulk.D025N017.done,EFLM36Bulk.D025N018.done,True.intro⟩
end EFLM36Bulk.D025N002

namespace EFLM36Bulk.D025N027
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false]] 11 [11,10,10,10,10,10,10,8,8,8,0] [0,1,1,1,1,1,1,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D025N028.done,True.intro⟩
end EFLM36Bulk.D025N027

namespace EFLM36Bulk.D026N003
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T080.g650,[10,9,4,5,6,2,7,3,8,0,1,11,12]⟩,⟨EFLM36Tree.T080.g650,[10,9,4,5,2,7,6,3,8,0,1,11,12]⟩,⟨EFLM36Tree.T080.g650,[10,9,4,5,2,7,3,8,6,0,1,11,12]⟩,⟨EFLM36Tree.T080.g650,[10,9,4,2,7,5,6,3,8,0,1,11,12]⟩,⟨EFLM36Tree.T080.g650,[10,9,4,2,7,5,3,8,6,0,1,11,12]⟩,⟨EFLM36Tree.T080.g650,[10,9,4,2,7,3,8,5,6,0,1,11,12]⟩,⟨EFLM36Tree.T080.g649,[10,9,4,1,6,2,7,3,8,0,5,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[true,false,false,false,false,false,false,true,true,false,false]] 11 [11,10,10,10,10,10,10,9,9,0,0] [0,1,1,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D026N003

namespace EFLM36Bulk.D026N004
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T062.g505,[10,9,4,5,2,3,6,1,7,0,8,11,12]⟩,⟨EFLM36Tree.T062.g505,[10,9,4,5,2,3,1,7,6,0,8,11,12]⟩,⟨EFLM36Tree.T062.g505,[10,9,4,5,2,6,3,1,7,0,8,11,12]⟩,⟨EFLM36Tree.T062.g505,[10,9,4,5,2,6,1,7,3,0,8,11,12]⟩,⟨EFLM36Tree.T062.g505,[10,9,4,5,2,1,7,3,6,0,8,11,12]⟩,⟨EFLM36Tree.T062.g505,[10,9,4,5,2,1,7,6,3,0,8,11,12]⟩,⟨EFLM36Tree.T061.g504,[10,9,4,5,3,0,6,1,7,2,8,11,12]⟩,⟨EFLM36Tree.T062.g505,[10,9,4,5,6,2,3,1,7,0,8,11,12]⟩,⟨EFLM36Tree.T062.g505,[10,9,4,5,6,2,1,7,3,0,8,11,12]⟩,⟨EFLM36Tree.T062.g505,[10,9,4,5,6,1,7,2,3,0,8,11,12]⟩,⟨EFLM36Tree.T062.g505,[10,9,4,5,1,7,2,3,6,0,8,11,12]⟩,⟨EFLM36Tree.T062.g505,[10,9,4,5,1,7,2,6,3,0,8,11,12]⟩,⟨EFLM36Tree.T061.g504,[10,9,4,5,0,6,3,1,7,2,8,11,12]⟩,⟨EFLM36Tree.T062.g505,[10,9,4,5,1,7,6,2,3,0,8,11,12]⟩,⟨EFLM36Tree.T061.g504,[10,9,4,5,0,6,1,7,3,2,8,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[true,true,false,false,false,false,false,true,false,false,false]] 11 [11,11,10,10,10,10,10,9,8,0,0] [0,0,1,1,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D026N004
