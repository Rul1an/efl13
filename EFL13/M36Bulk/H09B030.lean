module
public import EFL13.M36Bulk.H08B006
public import EFL13.M36Bulk.H08B007
public import EFL13.M36Bulk.H08B008
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T117
public import EFL13.M36Tree.T119
public import EFL13.M36Tree.T120
public import EFL13.M36Tree.T121
public import EFL13.M36Tree.T126
public import EFL13.M36Tree.T137
public import EFL13.M36Tree.T138
@[expose] public section

namespace EFLM36Bulk.D007N007
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T117.g951,[11,10,5,2,8,3,4,7,1,0,6,9,12]⟩,⟨EFLM36Tree.T117.g951,[11,10,5,2,8,3,7,4,1,0,6,9,12]⟩,⟨EFLM36Tree.T117.g952,[11,10,5,2,8,4,6,7,0,1,3,9,12]⟩,⟨EFLM36Tree.T117.g949,[11,10,5,1,7,4,2,8,3,0,6,9,12]⟩,⟨EFLM36Tree.T117.g949,[11,10,5,1,7,4,2,8,0,6,3,9,12]⟩,⟨EFLM36Tree.T117.g951,[11,10,5,2,8,7,3,4,1,0,6,9,12]⟩,⟨EFLM36Tree.T117.g952,[11,10,5,2,8,6,4,7,0,1,3,9,12]⟩,⟨EFLM36Tree.T117.g952,[11,10,5,2,8,6,7,4,0,1,3,9,12]⟩,⟨EFLM36Tree.T117.g950,[11,10,5,1,7,6,2,8,0,3,4,9,12]⟩,⟨EFLM36Tree.T117.g949,[11,10,5,1,7,2,8,4,3,0,6,9,12]⟩,⟨EFLM36Tree.T117.g949,[11,10,5,1,7,2,8,4,0,6,3,9,12]⟩,⟨EFLM36Tree.T117.g950,[11,10,5,1,7,2,8,6,0,3,4,9,12]⟩]
theorem done : Node [[false,true,true,true,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,true,true,true,false,false],[false,false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,40,40,36,36,36,32,0] [0,1,1,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N007

namespace EFLM36Bulk.D007N010
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false]] 9 [40,40,40,40,36,36,32,32,0] [1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N011.done,EFLM36Bulk.D007N016.done,EFLM36Bulk.D007N017.done,True.intro⟩
end EFLM36Bulk.D007N010

namespace EFLM36Bulk.D007N023
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false]] 9 [40,40,40,36,36,36,34,33,0] [1,1,1,1,1,1,1,1,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true,false],[false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N024.done,EFLM36Bulk.D007N025.done,EFLM36Bulk.D007N026.done,EFLM36Bulk.D007N027.done,True.intro⟩
end EFLM36Bulk.D007N023

namespace EFLM36Bulk.D007N028
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T120.g972,[11,10,2,3,4,5,7,1,0,6,8,9,12]⟩,⟨EFLM36Tree.T120.g972,[11,10,2,3,4,7,5,1,0,6,8,9,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,4,5,3,6,7,0,1,2,9,8,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,4,5,3,1,7,2,0,6,9,8,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,4,5,3,1,7,0,6,2,9,8,12]⟩,⟨EFLM36Tree.T120.g972,[11,10,2,3,7,4,5,1,0,6,8,9,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,4,5,6,3,7,0,1,2,9,8,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,4,5,6,7,3,0,1,2,9,8,12]⟩,⟨EFLM36Tree.T120.g971,[11,10,4,5,6,1,7,0,2,3,9,8,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,4,5,1,7,3,2,0,6,9,8,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,4,5,1,7,3,0,6,2,9,8,12]⟩,⟨EFLM36Tree.T120.g971,[11,10,4,5,1,7,6,0,2,3,9,8,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,true,false,false]] 9 [40,40,40,36,36,36,35,32,0] [1,1,1,1,1,1,0,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N028

namespace EFLM36Bulk.D007N029
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false,false]] 9 [40,40,40,37,36,36,34,32,0] [1,1,1,0,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true,false],[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N030.done,EFLM36Bulk.D007N031.done,EFLM36Bulk.D007N032.done,EFLM36Bulk.D007N033.done,True.intro⟩
end EFLM36Bulk.D007N029

namespace EFLM36Bulk.D007N034
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T120.g969,[11,10,3,1,7,4,5,2,0,6,8,9,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,3,1,7,4,5,0,6,2,8,9,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,4,1,7,3,5,2,0,6,9,8,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,4,1,7,3,5,0,6,2,9,8,12]⟩,⟨EFLM36Tree.T120.g970,[11,10,3,1,7,5,6,0,4,2,8,9,12]⟩,⟨EFLM36Tree.T120.g970,[11,10,3,1,7,5,6,0,2,4,8,9,12]⟩,⟨EFLM36Tree.T137.g1112,[11,10,4,3,8,5,7,2,1,6,9,0,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,4,1,7,5,3,2,0,6,9,8,12]⟩,⟨EFLM36Tree.T120.g969,[11,10,4,1,7,5,3,0,6,2,9,8,12]⟩,⟨EFLM36Tree.T120.g971,[11,10,4,1,7,5,6,0,2,3,9,8,12]⟩,⟨EFLM36Tree.T120.g970,[11,10,3,1,7,6,5,0,4,2,8,9,12]⟩,⟨EFLM36Tree.T120.g970,[11,10,3,1,7,6,5,0,2,4,8,9,12]⟩,⟨EFLM36Tree.T137.g1112,[11,10,4,3,8,7,5,2,1,6,9,0,12]⟩,⟨EFLM36Tree.T120.g971,[11,10,4,1,7,6,5,0,2,3,9,8,12]⟩,⟨EFLM36Tree.T138.g1113,[11,10,5,3,8,6,7,1,2,4,0,9,12]⟩,⟨EFLM36Tree.T119.g968,[11,10,5,0,6,1,7,2,3,4,9,8,12]⟩,⟨EFLM36Tree.T119.g968,[11,10,5,0,6,1,7,2,4,3,9,8,12]⟩,⟨EFLM36Tree.T137.g1110,[11,10,5,2,7,3,8,4,1,6,0,9,12]⟩,⟨EFLM36Tree.T119.g968,[11,10,5,0,6,1,7,4,2,3,9,8,12]⟩,⟨EFLM36Tree.T137.g1110,[11,10,5,2,7,3,8,1,6,4,0,9,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,40,36,36,36,34,32,0] [0,1,1,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N034

namespace EFLM36Bulk.D007N036
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,false,true,false,false]] 9 [40,40,40,38,36,36,33,32,0] [1,1,1,0,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true,false],[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N037.done,EFLM36Bulk.D007N038.done,EFLM36Bulk.D007N039.done,EFLM36Bulk.D007N040.done,True.intro⟩
end EFLM36Bulk.D007N036

namespace EFLM36Bulk.D007N041
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T120.g973,[11,10,6,7,3,4,5,0,1,2,8,9,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,6,7,4,3,5,0,1,2,9,8,12]⟩,⟨EFLM36Tree.T138.g1114,[11,10,6,7,4,5,8,1,2,3,9,0,12]⟩,⟨EFLM36Tree.T120.g973,[11,10,6,7,4,5,3,0,1,2,9,8,12]⟩,⟨EFLM36Tree.T138.g1114,[11,10,6,7,4,8,5,1,2,3,9,0,12]⟩,⟨EFLM36Tree.T138.g1113,[11,10,6,7,5,3,8,1,2,4,0,9,12]⟩,⟨EFLM36Tree.T138.g1114,[11,10,6,7,8,4,5,1,2,3,9,0,12]⟩,⟨EFLM36Tree.T138.g1113,[11,10,6,7,3,8,5,1,2,4,0,9,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,true,false,false,false,false,false],[false,false,false,false,true,false,false,false,false]] 9 [40,40,40,38,37,36,32,32,0] [1,1,1,0,0,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N041

namespace EFLM36Bulk.D007N042
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T120.g970,[11,10,6,1,7,3,5,0,4,2,8,9,12]⟩,⟨EFLM36Tree.T120.g970,[11,10,6,1,7,3,5,0,2,4,8,9,12]⟩,⟨EFLM36Tree.T137.g1112,[11,10,7,3,8,4,5,2,1,6,9,0,12]⟩,⟨EFLM36Tree.T120.g971,[11,10,6,1,7,4,5,0,2,3,9,8,12]⟩,⟨EFLM36Tree.T138.g1113,[11,10,6,3,8,5,7,1,2,4,0,9,12]⟩,⟨EFLM36Tree.T138.g1113,[11,10,6,3,8,7,5,1,2,4,0,9,12]⟩,⟨EFLM36Tree.T137.g1111,[11,10,6,2,7,3,8,1,4,5,9,0,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,40,38,36,36,32,32,0] [0,1,1,0,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N042

namespace EFLM36Bulk.D007N044
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false]] 9 [40,40,40,36,36,36,32,32,0] [1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N045.done,EFLM36Bulk.D007N046.done,EFLM36Bulk.D007N047.done,True.intro⟩
end EFLM36Bulk.D007N044

namespace EFLM36Bulk.D007N050
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false]] 9 [40,40,40,36,36,33,32,32,0] [1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false,false],[false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N051.done,EFLM36Bulk.D007N057.done,EFLM36Bulk.D007N058.done,EFLM36Bulk.D007N059.done,True.intro⟩
end EFLM36Bulk.D007N050

namespace EFLM36Bulk.D007N060
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T126.g1018,[11,10,5,7,2,6,4,1,3,8,0,9,12]⟩,⟨EFLM36Tree.T126.g1018,[11,10,5,7,2,4,6,1,3,8,9,0,12]⟩,⟨EFLM36Tree.T126.g1018,[11,10,5,7,4,2,6,1,3,9,8,0,12]⟩,⟨EFLM36Tree.T126.g1019,[11,10,5,7,6,3,4,1,2,0,9,8,12]⟩,⟨EFLM36Tree.T126.g1019,[11,10,5,7,3,6,4,1,2,9,0,8,12]⟩,⟨EFLM36Tree.T121.g977,[11,10,5,6,3,4,7,0,1,8,9,2,12]⟩,⟨EFLM36Tree.T126.g1019,[11,10,5,7,3,4,6,1,2,9,0,8,12]⟩,⟨EFLM36Tree.T121.g977,[11,10,5,6,3,7,4,0,1,8,9,2,12]⟩,⟨EFLM36Tree.T120.g976,[11,10,5,6,4,1,7,0,3,9,8,2,12]⟩,⟨EFLM36Tree.T121.g977,[11,10,5,6,7,3,4,0,1,8,9,2,12]⟩,⟨EFLM36Tree.T137.g1109,[11,10,4,6,7,3,8,1,2,0,5,9,12]⟩,⟨EFLM36Tree.T120.g976,[11,10,5,6,1,7,4,0,3,9,8,2,12]⟩,⟨EFLM36Tree.T137.g1109,[11,10,4,6,3,8,7,1,2,0,5,9,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false]] 9 [40,40,40,37,36,32,32,32,0] [1,1,1,0,1,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D007N060
