module
public import EFL13.M36Bulk.H08B008
public import EFL13.M36Bulk.H08B009
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T038
public import EFL13.M36Tree.T045
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T083
public import EFL13.M36Tree.T084
public import EFL13.M36Tree.T091
public import EFL13.M36Tree.T112
public import EFL13.M36Tree.T118
public import EFL13.M36Tree.T120
public import EFL13.M36Tree.T125
public import EFL13.M36Tree.T137
@[expose] public section

namespace EFLM36Bulk.D007N061
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T125.g1014,[11,10,5,1,7,2,6,3,4,8,0,9,12]⟩,⟨EFLM36Tree.T125.g1016,[11,10,5,1,7,6,4,2,3,0,9,8,12]⟩,⟨EFLM36Tree.T125.g1016,[11,10,5,1,7,4,6,2,3,9,0,8,12]⟩,⟨EFLM36Tree.T125.g1016,[11,10,5,1,7,6,4,3,2,0,9,8,12]⟩,⟨EFLM36Tree.T125.g1016,[11,10,5,1,7,4,6,3,2,9,0,8,12]⟩,⟨EFLM36Tree.T120.g975,[11,10,5,1,7,3,4,0,6,8,9,2,12]⟩,⟨EFLM36Tree.T125.g1015,[11,10,5,1,7,3,4,2,6,9,8,0,12]⟩,⟨EFLM36Tree.T120.g976,[11,10,5,1,7,4,6,0,3,9,8,2,12]⟩,⟨EFLM36Tree.T120.g976,[11,10,5,1,7,6,4,0,3,9,8,2,12]⟩,⟨EFLM36Tree.T137.g1109,[11,10,4,3,8,6,7,1,2,0,5,9,12]⟩,⟨EFLM36Tree.T120.g974,[11,10,5,0,6,1,7,3,4,8,9,2,12]⟩,⟨EFLM36Tree.T137.g1108,[11,10,4,2,7,3,8,1,6,0,5,9,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,40,36,36,32,32,32,0] [0,1,1,1,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N061

namespace EFLM36Bulk.D008N039
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T091.g743,[10,9,0,3,4,2,6,5,1,7,8,11,12]⟩,⟨EFLM36Tree.T091.g743,[10,9,0,3,4,6,2,5,1,7,8,11,12]⟩,⟨EFLM36Tree.T091.g740,[10,9,0,3,4,1,6,5,2,7,8,11,12]⟩,⟨EFLM36Tree.T091.g743,[10,9,0,3,2,4,6,5,1,7,8,11,12]⟩,⟨EFLM36Tree.T091.g743,[10,9,0,3,2,6,4,5,1,7,8,11,12]⟩,⟨EFLM36Tree.T084.g681,[10,7,9,4,5,1,6,3,2,0,8,11,12]⟩,⟨EFLM36Tree.T091.g743,[10,9,0,3,6,4,2,5,1,7,8,11,12]⟩,⟨EFLM36Tree.T091.g743,[10,9,0,3,6,2,4,5,1,7,8,11,12]⟩,⟨EFLM36Tree.T084.g681,[10,9,7,4,5,1,6,3,0,2,8,11,12]⟩,⟨EFLM36Tree.T091.g740,[10,9,0,3,1,6,4,5,2,7,8,11,12]⟩,⟨EFLM36Tree.T084.g681,[10,7,9,4,1,6,5,3,2,0,8,11,12]⟩,⟨EFLM36Tree.T084.g681,[10,9,7,4,1,6,5,3,0,2,8,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,true,false,true,false,false,false],[false,false,false,false,false,false,true,false,false]] 9 [40,40,40,38,36,34,33,0,0] [1,1,1,0,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N039

namespace EFLM36Bulk.D008N040
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T091.g743,[10,9,0,2,3,4,6,5,1,7,8,11,12]⟩,⟨EFLM36Tree.T091.g743,[10,9,0,2,3,6,4,5,1,7,8,11,12]⟩,⟨EFLM36Tree.T084.g681,[10,7,9,5,4,1,6,3,2,0,8,11,12]⟩,⟨EFLM36Tree.T091.g743,[10,9,0,2,6,3,4,5,1,7,8,11,12]⟩,⟨EFLM36Tree.T084.g681,[10,7,9,5,1,6,4,3,2,0,8,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,true,false,true,false,false,false],[false,false,false,false,false,true,false,false,false]] 9 [40,40,40,38,36,35,32,0,0] [1,1,1,0,1,0,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N040

namespace EFLM36Bulk.D008N041
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T091.g743,[10,9,0,6,3,4,2,5,1,7,8,11,12]⟩,⟨EFLM36Tree.T091.g743,[10,9,0,6,3,2,4,5,1,7,8,11,12]⟩,⟨EFLM36Tree.T084.g681,[10,9,7,5,4,1,6,3,0,2,8,11,12]⟩,⟨EFLM36Tree.T091.g743,[10,9,0,6,2,3,4,5,1,7,8,11,12]⟩,⟨EFLM36Tree.T084.g681,[10,9,7,5,1,6,4,3,0,2,8,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,true,false,true,false,false,false],[false,false,false,false,true,false,false,false,false]] 9 [40,40,40,38,37,34,32,0,0] [1,1,1,0,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N041

namespace EFLM36Bulk.D008N042
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T091.g740,[10,9,0,1,6,3,4,5,2,7,8,11,12]⟩,⟨EFLM36Tree.T084.g681,[10,7,9,1,6,4,5,3,2,0,8,11,12]⟩,⟨EFLM36Tree.T084.g681,[10,9,7,1,6,4,5,3,0,2,8,11,12]⟩,⟨EFLM36Tree.T084.g681,[10,7,9,1,6,5,4,3,2,0,8,11,12]⟩,⟨EFLM36Tree.T084.g681,[10,9,7,1,6,5,4,3,0,2,8,11,12]⟩,⟨EFLM36Tree.T083.g677,[10,7,9,0,5,1,6,3,2,4,8,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,true,false,true,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,40,38,36,34,32,0,0] [0,1,1,0,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N042

namespace EFLM36Bulk.D008N045
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,false,false,false]] 9 [40,40,40,36,36,34,32,0,0] [1,1,1,1,1,1,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false,false],[false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D008N046.done,EFLM36Bulk.D008N047.done,EFLM36Bulk.D008N048.done,EFLM36Bulk.D008N049.done,True.intro⟩
end EFLM36Bulk.D008N045

namespace EFLM36Bulk.D009N053
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T046.g375,[9,6,8,2,3,5,4,0,1,7,10,11,12]⟩,⟨EFLM36Tree.T046.g375,[9,6,8,2,3,4,5,0,1,7,10,11,12]⟩,⟨EFLM36Tree.T045.g374,[9,8,2,6,4,1,5,3,7,0,10,11,12]⟩,⟨EFLM36Tree.T046.g375,[9,6,8,2,5,3,4,0,1,7,10,11,12]⟩,⟨EFLM36Tree.T046.g375,[9,6,8,2,5,4,3,0,1,7,10,11,12]⟩,⟨EFLM36Tree.T045.g374,[9,8,6,2,4,1,5,3,0,7,10,11,12]⟩,⟨EFLM36Tree.T046.g375,[9,6,8,2,4,3,5,0,1,7,10,11,12]⟩,⟨EFLM36Tree.T046.g375,[9,6,8,2,4,5,3,0,1,7,10,11,12]⟩,⟨EFLM36Tree.T045.g374,[9,6,8,2,4,1,5,0,3,7,10,11,12]⟩,⟨EFLM36Tree.T045.g374,[9,8,2,6,1,5,4,3,7,0,10,11,12]⟩,⟨EFLM36Tree.T045.g374,[9,8,6,2,1,5,4,3,0,7,10,11,12]⟩,⟨EFLM36Tree.T045.g374,[9,6,8,2,1,5,4,0,3,7,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false]] 9 [40,40,40,36,34,33,0,0,0] [1,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N053

namespace EFLM36Bulk.D009N054
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T045.g368,[9,8,0,4,2,3,5,1,6,7,10,11,12]⟩,⟨EFLM36Tree.T045.g368,[9,8,0,4,2,5,3,1,6,7,10,11,12]⟩,⟨EFLM36Tree.T045.g367,[9,8,0,4,3,1,5,2,6,7,10,11,12]⟩,⟨EFLM36Tree.T045.g368,[9,8,0,4,5,2,3,1,6,7,10,11,12]⟩,⟨EFLM36Tree.T045.g367,[9,8,0,4,1,5,3,2,6,7,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[false,false,false,false,true,false,false,false,false]] 9 [40,40,40,36,35,32,0,0,0] [1,1,1,1,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N054

namespace EFLM36Bulk.D009N055
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T045.g368,[9,0,8,4,2,3,5,6,1,7,10,11,12]⟩,⟨EFLM36Tree.T045.g368,[9,0,8,4,2,5,3,6,1,7,10,11,12]⟩,⟨EFLM36Tree.T045.g367,[9,0,8,4,3,1,5,6,2,7,10,11,12]⟩,⟨EFLM36Tree.T045.g368,[9,0,8,4,5,2,3,6,1,7,10,11,12]⟩,⟨EFLM36Tree.T045.g367,[9,0,8,4,1,5,3,6,2,7,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[false,false,false,true,false,false,false,false,false]] 9 [40,40,40,37,34,32,0,0,0] [1,1,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N055

namespace EFLM36Bulk.D009N056
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T038.g318,[9,8,0,5,1,3,4,2,6,7,10,11,12]⟩,⟨EFLM36Tree.T046.g377,[9,6,8,0,4,3,5,2,1,7,10,11,12]⟩,⟨EFLM36Tree.T046.g377,[9,8,6,0,4,3,5,1,2,7,10,11,12]⟩,⟨EFLM36Tree.T046.g377,[9,6,8,0,4,5,3,2,1,7,10,11,12]⟩,⟨EFLM36Tree.T046.g377,[9,8,6,0,4,5,3,1,2,7,10,11,12]⟩,⟨EFLM36Tree.T046.g376,[9,6,8,0,4,1,5,2,3,7,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,40,36,34,32,0,0,0] [0,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N056

namespace EFLM36Bulk.D025N004
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false]] 9 [40,40,40,40,40,36,34,33,0] [1,1,1,1,1,1,1,1,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true,false],[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D025N005.done,EFLM36Bulk.D025N006.done,EFLM36Bulk.D025N007.done,EFLM36Bulk.D025N008.done,True.intro⟩
end EFLM36Bulk.D025N004

namespace EFLM36Bulk.D025N009
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g905,[11,1,3,4,5,6,2,0,7,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,4,5,6,0,7,2,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,4,5,2,6,0,7,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,4,5,2,0,7,6,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,4,5,0,7,6,2,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,4,5,0,7,2,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,4,5,6,1,7,2,8,9,10,0,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,4,2,5,6,0,7,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,4,2,5,0,7,6,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,4,2,0,7,5,6,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,4,0,7,5,6,2,8,9,10,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,4,0,7,5,2,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,4,5,1,7,6,2,8,9,10,0,12]⟩,⟨EFLM36Tree.T112.g905,[11,1,3,4,0,7,2,5,6,8,9,10,12]⟩,⟨EFLM36Tree.T118.g955,[11,3,4,5,1,7,2,8,6,9,10,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,true,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,true,false,false]] 9 [40,40,40,40,40,36,35,32,0] [1,1,1,1,1,1,0,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D025N009
