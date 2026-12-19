module
public import EFL13.M36Bulk.H07B004
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T083
public import EFL13.M36Tree.T084
public import EFL13.M36Tree.T091
public import EFL13.M36Tree.T092
public import EFL13.M36Tree.T114
public import EFL13.M36Tree.T115
public import EFL13.M36Tree.T119
public import EFL13.M36Tree.T120
public import EFL13.M36Tree.T121
public import EFL13.M36Tree.T125
public import EFL13.M36Tree.T126
public import EFL13.M36Tree.T137
public import EFL13.M36Tree.T138
@[expose] public section

namespace EFLM36Bulk.D007N039
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T120.g973,[11,10,6,3,7,4,5,0,1,2,8,9,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,6,4,7,3,5,0,1,2,9,8,12]⟩,⟨EFLM36Tree.T138.g1114,[11,10,6,4,7,5,8,1,2,3,9,0,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,6,4,7,5,3,0,1,2,9,8,12]⟩,⟨EFLM36Tree.T138.g1114,[11,10,6,4,7,8,5,1,2,3,9,0,12]⟩,⟨EFLM36Tree.T138.g1113,[11,10,6,5,7,3,8,1,2,4,0,9,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false]] 8 [80,80,76,73,72,66,64,0] [1,1,0,0,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N039

namespace EFLM36Bulk.D007N040
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T120.g970,[11,10,6,3,1,7,5,0,4,2,8,9,12]⟩,⟨EFLM36Tree.T120.g970,[11,10,6,3,1,7,5,0,2,4,8,9,12]⟩,⟨EFLM36Tree.T137.g1112,[11,10,7,4,3,8,5,2,1,6,9,0,12]⟩,⟨EFLM36Tree.T120.g971,[11,10,6,4,1,7,5,0,2,3,9,8,12]⟩,⟨EFLM36Tree.T138.g1113,[11,10,6,5,3,8,7,1,2,4,0,9,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false]] 8 [81,80,76,72,72,66,64,0] [0,1,0,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N040

namespace EFLM36Bulk.D007N045
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T120.g969,[11,10,1,7,3,4,5,2,0,6,8,9,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,1,7,3,4,5,0,6,2,8,9,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,1,7,4,3,5,2,0,6,9,8,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,1,7,4,3,5,0,6,2,9,8,12]⟩,⟨EFLM36Tree.T120.g970,[11,10,1,7,3,5,6,0,4,2,8,9,12]⟩,⟨EFLM36Tree.T120.g970,[11,10,1,7,3,5,6,0,2,4,8,9,12]⟩,⟨EFLM36Tree.T137.g1112,[11,10,3,8,4,5,7,2,1,6,9,0,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,1,7,4,5,3,2,0,6,9,8,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,1,7,4,5,3,0,6,2,9,8,12]⟩,⟨EFLM36Tree.T120.g971,[11,10,1,7,4,5,6,0,2,3,9,8,12]⟩,⟨EFLM36Tree.T120.g970,[11,10,1,7,3,6,5,0,4,2,8,9,12]⟩,⟨EFLM36Tree.T120.g970,[11,10,1,7,3,6,5,0,2,4,8,9,12]⟩,⟨EFLM36Tree.T137.g1112,[11,10,3,8,4,7,5,2,1,6,9,0,12]⟩,⟨EFLM36Tree.T120.g971,[11,10,1,7,4,6,5,0,2,3,9,8,12]⟩,⟨EFLM36Tree.T138.g1113,[11,10,3,8,5,6,7,1,2,4,0,9,12]⟩,⟨EFLM36Tree.T119.g968,[11,10,0,6,5,1,7,2,3,4,9,8,12]⟩,⟨EFLM36Tree.T119.g968,[11,10,0,6,5,1,7,2,4,3,9,8,12]⟩,⟨EFLM36Tree.T137.g1110,[11,10,2,7,5,3,8,4,1,6,0,9,12]⟩,⟨EFLM36Tree.T119.g968,[11,10,0,6,5,1,7,4,2,3,9,8,12]⟩,⟨EFLM36Tree.T137.g1110,[11,10,2,7,5,3,8,1,6,4,0,9,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false]] 8 [80,80,72,72,72,65,64,0] [1,1,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N045

namespace EFLM36Bulk.D007N046
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T120.g970,[11,10,1,7,6,3,5,0,4,2,8,9,12]⟩,⟨EFLM36Tree.T120.g970,[11,10,1,7,6,3,5,0,2,4,8,9,12]⟩,⟨EFLM36Tree.T137.g1112,[11,10,3,8,7,4,5,2,1,6,9,0,12]⟩,⟨EFLM36Tree.T120.g971,[11,10,1,7,6,4,5,0,2,3,9,8,12]⟩,⟨EFLM36Tree.T138.g1113,[11,10,3,8,6,5,7,1,2,4,0,9,12]⟩,⟨EFLM36Tree.T138.g1113,[11,10,3,8,6,7,5,1,2,4,0,9,12]⟩,⟨EFLM36Tree.T137.g1111,[11,10,2,7,6,3,8,1,4,5,9,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,true,false,false,false,false,false]] 8 [80,80,73,72,72,64,64,0] [1,1,0,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N046

namespace EFLM36Bulk.D007N047
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T119.g968,[11,10,0,6,1,7,5,2,3,4,9,8,12]⟩,⟨EFLM36Tree.T119.g968,[11,10,0,6,1,7,5,2,4,3,9,8,12]⟩,⟨EFLM36Tree.T137.g1110,[11,10,2,7,3,8,5,4,1,6,0,9,12]⟩,⟨EFLM36Tree.T119.g968,[11,10,0,6,1,7,5,4,2,3,9,8,12]⟩,⟨EFLM36Tree.T137.g1110,[11,10,2,7,3,8,5,1,6,4,0,9,12]⟩,⟨EFLM36Tree.T137.g1111,[11,10,2,7,3,8,6,1,4,5,9,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,80,72,72,72,64,64,0] [0,1,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N047

namespace EFLM36Bulk.D007N051
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false]] 8 [80,80,72,72,66,65,64,0] [1,1,1,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false],[false,false,false,false,true,false,false],[false,false,false,true,false,false,false],[false,true,false,false,false,false,false],[true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N052.done,EFLM36Bulk.D007N053.done,EFLM36Bulk.D007N054.done,EFLM36Bulk.D007N055.done,EFLM36Bulk.D007N056.done,True.intro⟩
end EFLM36Bulk.D007N051

namespace EFLM36Bulk.D007N057
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T114.g928,[11,10,6,4,5,1,3,2,0,9,7,8,12]⟩,⟨EFLM36Tree.T114.g928,[11,10,6,4,5,1,3,0,2,9,7,8,12]⟩,⟨EFLM36Tree.T126.g1017,[11,10,5,3,4,2,6,1,7,9,8,0,12]⟩,⟨EFLM36Tree.T115.g929,[11,10,6,2,3,4,5,0,1,8,9,7,12]⟩,⟨EFLM36Tree.T126.g1019,[11,10,5,3,4,6,7,1,2,9,0,8,12]⟩,⟨EFLM36Tree.T126.g1019,[11,10,5,3,4,7,6,1,2,9,0,8,12]⟩,⟨EFLM36Tree.T125.g1015,[11,10,5,3,4,1,7,2,6,9,8,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,true,false,false,false]] 8 [80,80,72,72,67,64,64,0] [1,1,1,1,0,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N057

namespace EFLM36Bulk.D007N058
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T126.g1018,[11,10,5,2,7,6,4,1,3,8,0,9,12]⟩,⟨EFLM36Tree.T126.g1018,[11,10,5,2,7,4,6,1,3,8,9,0,12]⟩,⟨EFLM36Tree.T126.g1018,[11,10,5,4,7,2,6,1,3,9,8,0,12]⟩,⟨EFLM36Tree.T126.g1019,[11,10,5,6,7,3,4,1,2,0,9,8,12]⟩,⟨EFLM36Tree.T126.g1019,[11,10,5,3,7,6,4,1,2,9,0,8,12]⟩,⟨EFLM36Tree.T121.g977,[11,10,5,3,6,4,7,0,1,8,9,2,12]⟩,⟨EFLM36Tree.T126.g1019,[11,10,5,3,7,4,6,1,2,9,0,8,12]⟩,⟨EFLM36Tree.T121.g977,[11,10,5,3,6,7,4,0,1,8,9,2,12]⟩,⟨EFLM36Tree.T120.g976,[11,10,5,4,6,1,7,0,3,9,8,2,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,true,false,false,false,false,false]] 8 [80,80,73,72,66,64,64,0] [1,1,0,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N058

namespace EFLM36Bulk.D007N059
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T125.g1014,[11,10,5,2,1,7,6,3,4,8,0,9,12]⟩,⟨EFLM36Tree.T125.g1016,[11,10,5,6,1,7,4,2,3,0,9,8,12]⟩,⟨EFLM36Tree.T125.g1016,[11,10,5,4,1,7,6,2,3,9,0,8,12]⟩,⟨EFLM36Tree.T125.g1016,[11,10,5,6,1,7,4,3,2,0,9,8,12]⟩,⟨EFLM36Tree.T125.g1016,[11,10,5,4,1,7,6,3,2,9,0,8,12]⟩,⟨EFLM36Tree.T120.g975,[11,10,5,3,1,7,4,0,6,8,9,2,12]⟩,⟨EFLM36Tree.T125.g1015,[11,10,5,3,1,7,4,2,6,9,8,0,12]⟩,⟨EFLM36Tree.T120.g976,[11,10,5,4,1,7,6,0,3,9,8,2,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,80,72,72,66,64,64,0] [0,1,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N059

namespace EFLM36Bulk.D008N046
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T091.g742,[10,9,0,5,3,4,2,1,6,7,8,11,12]⟩,⟨EFLM36Tree.T092.g745,[10,9,0,5,3,4,6,1,2,7,8,11,12]⟩,⟨EFLM36Tree.T091.g742,[10,9,0,5,3,2,4,1,6,7,8,11,12]⟩,⟨EFLM36Tree.T091.g744,[10,9,0,5,4,2,6,1,3,7,8,11,12]⟩,⟨EFLM36Tree.T092.g745,[10,9,0,5,3,6,4,1,2,7,8,11,12]⟩,⟨EFLM36Tree.T091.g744,[10,9,0,5,4,6,2,1,3,7,8,11,12]⟩,⟨EFLM36Tree.T084.g684,[10,9,7,3,4,5,6,0,1,2,8,11,12]⟩,⟨EFLM36Tree.T091.g741,[10,9,0,5,4,1,6,3,2,7,8,11,12]⟩,⟨EFLM36Tree.T091.g741,[10,9,0,5,4,1,6,2,3,7,8,11,12]⟩,⟨EFLM36Tree.T083.g679,[10,9,7,3,4,1,6,0,5,2,8,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false]] 8 [80,80,72,72,68,65,0,0] [1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N046

namespace EFLM36Bulk.D008N047
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T091.g742,[10,9,0,5,2,3,4,1,6,7,8,11,12]⟩,⟨EFLM36Tree.T091.g744,[10,9,0,5,2,4,6,1,3,7,8,11,12]⟩,⟨EFLM36Tree.T091.g744,[10,9,0,5,2,6,4,1,3,7,8,11,12]⟩,⟨EFLM36Tree.T091.g739,[10,9,0,5,2,1,6,3,4,7,8,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false]] 8 [80,80,72,72,69,64,0,0] [1,1,1,1,0,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N047

namespace EFLM36Bulk.D008N048
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T092.g745,[10,9,0,5,6,3,4,1,2,7,8,11,12]⟩,⟨EFLM36Tree.T091.g744,[10,9,0,5,6,4,2,1,3,7,8,11,12]⟩,⟨EFLM36Tree.T084.g684,[10,9,7,3,5,4,6,0,1,2,8,11,12]⟩,⟨EFLM36Tree.T091.g744,[10,9,0,5,6,2,4,1,3,7,8,11,12]⟩,⟨EFLM36Tree.T084.g684,[10,9,7,3,5,6,4,0,1,2,8,11,12]⟩,⟨EFLM36Tree.T083.g680,[10,9,7,3,5,1,6,0,4,2,8,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,true,false,false,false,false,false]] 8 [80,80,73,72,68,64,0,0] [1,1,0,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N048
