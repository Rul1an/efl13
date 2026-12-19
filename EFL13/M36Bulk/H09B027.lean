module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T040
public import EFL13.M36Tree.T050
public import EFL13.M36Tree.T051
public import EFL13.M36Tree.T052
public import EFL13.M36Tree.T053
public import EFL13.M36Tree.T054
public import EFL13.M36Tree.T055
public import EFL13.M36Tree.T056
public import EFL13.M36Tree.T057
@[expose] public section

namespace EFLM36Bulk.D003N379
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T055.g452,[7,9,2,3,8,1,6,4,5,0,10,11,12]⟩,⟨EFLM36Tree.T054.g443,[7,9,1,2,8,3,6,0,4,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false]] 9 [71,40,35,32,32,32,0,0,0] [1,1,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N379

namespace EFLM36Bulk.D003N380
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g431,[0,9,8,7,2,4,3,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T057.g469,[1,9,8,7,2,4,5,0,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] 9 [71,41,34,32,32,32,0,0,0] [1,0,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N380

namespace EFLM36Bulk.D003N400
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g413,[9,7,0,6,8,1,5,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T040.g330,[9,7,0,6,8,4,1,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T051.g416,[9,6,1,7,8,2,0,5,3,4,10,11,12]⟩,⟨EFLM36Tree.T040.g330,[9,6,0,7,8,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T050.g413,[9,6,0,7,8,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,false,false,false]] 9 [72,36,36,34,33,33,0,0,0] [3,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N400

namespace EFLM36Bulk.D003N401
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g409,[9,7,0,6,8,3,1,4,2,5,10,11,12]⟩,⟨EFLM36Tree.T050.g414,[9,6,0,7,8,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,false,true,true,false,false,false,false]] 9 [72,36,36,35,33,32,0,0,0] [3,1,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N401

namespace EFLM36Bulk.D003N402
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T051.g415,[9,7,0,6,8,2,1,4,3,5,10,11,12]⟩,⟨EFLM36Tree.T040.g329,[9,6,0,7,8,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T051.g415,[9,6,0,7,8,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false]] 9 [72,37,36,34,33,32,0,0,0] [3,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N402

namespace EFLM36Bulk.D003N403
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g408,[9,7,0,6,8,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false]] 9 [72,37,36,35,32,32,0,0,0] [3,0,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N403

namespace EFLM36Bulk.D003N404
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g412,[9,6,0,7,8,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false]] 9 [72,37,37,34,32,32,0,0,0] [3,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N404

namespace EFLM36Bulk.D003N405
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T052.g428,[9,8,1,5,7,4,3,6,2,0,10,11,12]⟩,⟨EFLM36Tree.T052.g428,[9,8,1,5,7,3,4,6,2,0,10,11,12]⟩,⟨EFLM36Tree.T051.g420,[9,8,1,5,7,0,4,6,2,3,10,11,12]⟩,⟨EFLM36Tree.T053.g435,[9,8,2,7,1,3,4,5,0,6,10,11,12]⟩,⟨EFLM36Tree.T053.g435,[9,8,2,7,1,4,3,5,0,6,10,11,12]⟩,⟨EFLM36Tree.T051.g422,[9,8,2,7,1,0,4,5,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g457,[9,8,1,7,0,2,3,5,4,6,10,11,12]⟩,⟨EFLM36Tree.T056.g455,[9,0,7,2,8,4,5,3,6,1,10,11,12]⟩,⟨EFLM36Tree.T052.g425,[9,5,7,3,8,2,1,0,6,4,10,11,12]⟩,⟨EFLM36Tree.T056.g459,[9,8,2,7,0,4,3,6,1,5,10,11,12]⟩,⟨EFLM36Tree.T055.g450,[9,8,1,7,6,3,4,5,2,0,10,11,12]⟩,⟨EFLM36Tree.T056.g460,[9,8,1,7,0,4,3,5,2,6,10,11,12]⟩,⟨EFLM36Tree.T055.g447,[9,8,1,7,6,2,3,5,4,0,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,false,true,false,false,false,false]] 9 [73,36,36,34,33,32,0,0,0] [2,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N405

namespace EFLM36Bulk.D003N406
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g434,[9,1,7,0,8,5,6,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T057.g470,[9,0,7,1,8,3,6,4,2,5,10,11,12]⟩,⟨EFLM36Tree.T052.g423,[9,5,7,0,8,2,1,4,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false]] 9 [73,36,36,35,32,32,0,0,0] [2,1,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N406

namespace EFLM36Bulk.D003N407
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g435,[9,1,7,2,8,5,6,0,3,4,10,11,12]⟩,⟨EFLM36Tree.T051.g422,[9,1,7,2,8,5,6,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T056.g458,[9,7,0,5,8,1,2,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g460,[9,0,7,1,8,5,4,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] 9 [73,37,36,34,32,32,0,0,0] [2,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N407

namespace EFLM36Bulk.D003N412
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g330,[9,0,7,6,8,5,4,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T040.g330,[9,0,6,7,8,5,2,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T050.g413,[9,0,7,6,8,4,1,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T051.g416,[9,1,6,7,8,5,2,0,3,4,10,11,12]⟩,⟨EFLM36Tree.T050.g413,[9,0,6,7,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,false,false,false,true,true,false,false,false]] 9 [72,36,34,34,33,33,0,0,0] [3,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N412

namespace EFLM36Bulk.D003N413
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g329,[9,0,6,7,8,5,2,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T051.g415,[9,0,7,6,8,4,2,1,3,5,10,11,12]⟩,⟨EFLM36Tree.T051.g415,[9,0,6,7,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,false,true,false,true,false,false,false,false]] 9 [72,36,35,34,33,32,0,0,0] [3,1,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N413
