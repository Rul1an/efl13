module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T040
public import EFL13.M36Tree.T050
public import EFL13.M36Tree.T051
public import EFL13.M36Tree.T052
public import EFL13.M36Tree.T053
public import EFL13.M36Tree.T055
public import EFL13.M36Tree.T056
public import EFL13.M36Tree.T057
@[expose] public section

namespace EFLM36Bulk.D003N365
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g329,[0,9,6,7,8,5,2,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T051.g415,[0,9,7,6,8,4,2,1,3,5,10,11,12]⟩,⟨EFLM36Tree.T051.g415,[0,9,6,7,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,false,true,false,true,false,false,false,false]] 9 [68,40,35,34,33,32,0,0,0] [3,1,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N365

namespace EFLM36Bulk.D003N366
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g412,[0,9,6,7,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false]] 9 [68,40,35,35,32,32,0,0,0] [3,1,0,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N366

namespace EFLM36Bulk.D003N367
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g409,[0,9,7,6,8,4,3,1,2,5,10,11,12]⟩,⟨EFLM36Tree.T050.g414,[0,9,6,7,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false]] 9 [68,41,34,34,33,32,0,0,0] [3,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N367

namespace EFLM36Bulk.D003N368
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g408,[0,9,7,6,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false]] 9 [68,41,35,34,32,32,0,0,0] [3,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N368

namespace EFLM36Bulk.D003N369
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T051.g420,[1,9,8,5,7,6,0,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T052.g428,[1,9,8,5,7,6,3,4,2,0,10,11,12]⟩,⟨EFLM36Tree.T052.g425,[7,9,5,3,8,0,2,1,6,4,10,11,12]⟩,⟨EFLM36Tree.T056.g455,[7,9,0,2,8,3,4,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T056.g459,[2,9,8,7,0,6,4,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T055.g450,[1,9,8,7,6,5,3,4,2,0,10,11,12]⟩,⟨EFLM36Tree.T055.g447,[1,9,8,7,6,5,2,3,4,0,10,11,12]⟩,⟨EFLM36Tree.T053.g435,[2,9,8,7,1,5,3,4,0,6,10,11,12]⟩,⟨EFLM36Tree.T053.g435,[2,9,8,7,1,5,4,3,0,6,10,11,12]⟩,⟨EFLM36Tree.T051.g422,[2,9,8,7,1,5,0,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g457,[1,9,8,7,0,5,2,3,4,6,10,11,12]⟩,⟨EFLM36Tree.T056.g460,[1,9,8,7,0,5,4,3,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[true,false,false,false,true,false,false,false,false]] 9 [69,40,34,34,33,32,0,0,0] [2,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N369

namespace EFLM36Bulk.D003N370
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g435,[7,9,1,2,8,0,5,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g422,[7,9,1,2,8,3,5,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T056.g460,[7,9,0,1,8,2,5,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g458,[0,9,7,5,8,4,1,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false]] 9 [69,40,35,34,32,32,0,0,0] [2,1,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N370

namespace EFLM36Bulk.D003N371
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g434,[7,9,1,0,8,4,5,6,2,3,10,11,12]⟩,⟨EFLM36Tree.T057.g470,[7,9,0,1,8,4,3,6,2,5,10,11,12]⟩,⟨EFLM36Tree.T052.g423,[7,9,5,0,8,4,2,1,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] 9 [69,41,34,34,32,32,0,0,0] [2,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N371

namespace EFLM36Bulk.D003N374
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T052.g425,[7,9,3,5,8,0,6,2,1,4,10,11,12]⟩,⟨EFLM36Tree.T056.g459,[2,9,7,8,0,6,1,4,3,5,10,11,12]⟩,⟨EFLM36Tree.T056.g455,[7,9,2,0,8,3,6,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T055.g447,[1,9,7,8,6,5,4,2,3,0,10,11,12]⟩,⟨EFLM36Tree.T051.g420,[1,9,5,8,7,6,2,0,4,3,10,11,12]⟩,⟨EFLM36Tree.T052.g428,[1,9,5,8,7,6,2,3,4,0,10,11,12]⟩,⟨EFLM36Tree.T055.g450,[1,9,7,8,6,5,2,3,4,0,10,11,12]⟩,⟨EFLM36Tree.T051.g422,[2,9,7,8,1,5,3,0,4,6,10,11,12]⟩,⟨EFLM36Tree.T053.g435,[2,9,7,8,1,5,0,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g460,[1,9,7,8,0,5,2,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g457,[1,9,7,8,0,5,4,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false]] 9 [70,40,34,33,33,32,0,0,0] [2,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N374

namespace EFLM36Bulk.D003N375
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g435,[7,9,2,1,8,0,5,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g422,[7,9,2,1,8,3,5,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T056.g460,[7,9,1,0,8,2,5,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g458,[0,9,5,7,8,4,1,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false]] 9 [70,40,35,33,32,32,0,0,0] [2,1,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N375

namespace EFLM36Bulk.D003N376
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T052.g428,[5,9,1,7,8,2,6,0,3,4,10,11,12]⟩,⟨EFLM36Tree.T051.g420,[5,9,1,7,8,2,6,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T055.g450,[7,9,1,6,8,2,5,3,4,0,10,11,12]⟩,⟨EFLM36Tree.T052.g429,[7,9,0,5,8,2,4,1,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false]] 9 [70,41,34,33,32,32,0,0,0] [2,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N376

namespace EFLM36Bulk.D003N377
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T056.g457,[7,9,1,0,8,4,5,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false]] 9 [70,41,35,32,32,32,0,0,0] [2,0,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N377

namespace EFLM36Bulk.D003N378
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T055.g451,[1,9,7,8,2,5,4,3,6,0,10,11,12]⟩,⟨EFLM36Tree.T055.g451,[1,9,8,7,2,5,3,4,6,0,10,11,12]⟩,⟨EFLM36Tree.T053.g432,[2,9,7,8,3,5,0,4,6,1,10,11,12]⟩,⟨EFLM36Tree.T053.g432,[7,9,2,3,8,0,5,6,4,1,10,11,12]⟩,⟨EFLM36Tree.T055.g451,[8,9,1,2,7,3,5,6,4,0,10,11,12]⟩,⟨EFLM36Tree.T055.g451,[8,9,2,1,7,3,6,5,4,0,10,11,12]⟩,⟨EFLM36Tree.T053.g431,[8,9,2,0,7,3,5,4,6,1,10,11,12]⟩,⟨EFLM36Tree.T053.g431,[8,9,0,2,7,3,4,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T055.g452,[2,9,7,8,3,6,1,4,5,0,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false]] 9 [71,40,34,33,32,32,0,0,0] [1,1,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N378
