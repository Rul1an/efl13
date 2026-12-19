module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T037
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T040
public import EFL13.M36Tree.T043
public import EFL13.M36Tree.T044
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T048
public import EFL13.M36Tree.T049
public import EFL13.M36Tree.T050
public import EFL13.M36Tree.T051
public import EFL13.M36Tree.T052
public import EFL13.M36Tree.T053
public import EFL13.M36Tree.T055
public import EFL13.M36Tree.T056
@[expose] public section

namespace EFLM36Bulk.D003N247
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T044.g363,[9,7,0,6,8,5,2,1,4,3,10,11,12]⟩,⟨EFLM36Tree.T037.g306,[9,7,2,5,8,3,0,4,6,1,10,11,12]⟩,⟨EFLM36Tree.T048.g394,[9,7,1,6,8,4,2,3,5,0,10,11,12]⟩,⟨EFLM36Tree.T049.g400,[2,7,9,8,0,6,3,1,5,4,10,11,12]⟩,⟨EFLM36Tree.T048.g392,[9,7,1,0,8,3,4,2,5,6,10,11,12]⟩,⟨EFLM36Tree.T046.g382,[2,7,9,8,0,6,3,4,5,1,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[true,false,true,false,false,true,false,false,false]] 9 [67,40,37,36,34,33,0,0,0] [2,1,0,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N247

namespace EFLM36Bulk.D003N248
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T046.g382,[9,7,2,0,8,5,4,3,6,1,10,11,12]⟩,⟨EFLM36Tree.T040.g327,[1,7,9,8,0,5,3,2,4,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[true,false,true,false,true,false,false,false,false]] 9 [67,40,37,36,35,32,0,0,0] [2,1,0,1,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N248

namespace EFLM36Bulk.D003N249
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T043.g356,[9,7,0,6,8,5,2,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T039.g324,[1,7,9,8,0,5,3,4,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false]] 9 [67,40,37,37,34,32,0,0,0] [2,1,0,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N249

namespace EFLM36Bulk.D003N250
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T043.g358,[9,7,1,6,8,3,0,4,5,2,10,11,12]⟩,⟨EFLM36Tree.T044.g363,[0,7,9,8,6,4,2,1,5,3,10,11,12]⟩,⟨EFLM36Tree.T049.g402,[9,7,1,0,8,4,3,2,5,6,10,11,12]⟩,⟨EFLM36Tree.T043.g356,[0,7,9,8,6,4,2,3,5,1,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[true,true,false,false,false,true,false,false,false]] 9 [67,41,36,36,34,33,0,0,0] [2,0,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N250

namespace EFLM36Bulk.D003N251
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T048.g392,[1,7,9,8,0,5,4,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[true,true,false,false,true,false,false,false,false]] 9 [67,41,36,36,35,32,0,0,0] [2,0,1,1,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N251

namespace EFLM36Bulk.D003N252
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T049.g402,[1,7,9,8,0,5,3,2,4,6,10,11,12]⟩,⟨EFLM36Tree.T048.g394,[1,7,9,8,6,5,3,2,4,0,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[true,true,true,false,false,false,false,false,false]] 9 [67,41,37,36,34,32,0,0,0] [2,0,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N252

namespace EFLM36Bulk.D003N259
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g330,[0,7,9,6,8,5,4,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T040.g330,[0,6,9,7,8,5,2,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T050.g413,[0,7,9,6,8,4,1,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T051.g416,[1,6,9,7,8,5,2,0,3,4,10,11,12]⟩,⟨EFLM36Tree.T050.g413,[0,6,9,7,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false]] 9 [66,40,36,36,33,33,0,0,0] [3,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N259

namespace EFLM36Bulk.D003N260
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g329,[0,6,9,7,8,5,2,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T051.g415,[0,7,9,6,8,4,2,1,3,5,10,11,12]⟩,⟨EFLM36Tree.T051.g415,[0,6,9,7,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[false,false,true,false,true,false,false,false,false]] 9 [66,40,37,36,33,32,0,0,0] [3,1,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N260

namespace EFLM36Bulk.D003N261
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g412,[0,6,9,7,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false]] 9 [66,40,37,37,32,32,0,0,0] [3,1,0,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N261

namespace EFLM36Bulk.D003N262
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g409,[0,7,9,6,8,4,3,1,2,5,10,11,12]⟩,⟨EFLM36Tree.T050.g414,[0,6,9,7,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false]] 9 [66,41,36,36,33,32,0,0,0] [3,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N262

namespace EFLM36Bulk.D003N263
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g408,[0,7,9,6,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false]] 9 [66,41,37,36,32,32,0,0,0] [3,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N263

namespace EFLM36Bulk.D003N264
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T051.g420,[1,8,9,5,7,6,0,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T052.g428,[1,8,9,5,7,6,3,4,2,0,10,11,12]⟩,⟨EFLM36Tree.T052.g425,[7,5,9,3,8,0,2,1,6,4,10,11,12]⟩,⟨EFLM36Tree.T056.g455,[7,0,9,2,8,3,4,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T056.g459,[2,8,9,7,0,6,4,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T055.g450,[1,8,9,7,6,5,3,4,2,0,10,11,12]⟩,⟨EFLM36Tree.T055.g447,[1,8,9,7,6,5,2,3,4,0,10,11,12]⟩,⟨EFLM36Tree.T053.g435,[2,8,9,7,1,5,3,4,0,6,10,11,12]⟩,⟨EFLM36Tree.T053.g435,[2,8,9,7,1,5,4,3,0,6,10,11,12]⟩,⟨EFLM36Tree.T051.g422,[2,8,9,7,1,5,0,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g457,[1,8,9,7,0,5,2,3,4,6,10,11,12]⟩,⟨EFLM36Tree.T056.g460,[1,8,9,7,0,5,4,3,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false]] 9 [67,40,36,36,33,32,0,0,0] [2,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N264
