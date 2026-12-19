module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T037
public import EFL13.M36Tree.T038
public import EFL13.M36Tree.T043
public import EFL13.M36Tree.T044
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T047
public import EFL13.M36Tree.T048
public import EFL13.M36Tree.T051
public import EFL13.M36Tree.T052
public import EFL13.M36Tree.T053
public import EFL13.M36Tree.T054
public import EFL13.M36Tree.T055
public import EFL13.M36Tree.T056
public import EFL13.M36Tree.T057
@[expose] public section

namespace EFLM36Bulk.D003N318
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T047.g388,[0,9,6,8,7,4,3,2,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false]] 9 [68,41,37,34,32,32,0,0,0] [3,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N318

namespace EFLM36Bulk.D003N319
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T044.g364,[7,2,9,0,8,1,6,3,4,5,10,11,12]⟩,⟨EFLM36Tree.T044.g365,[7,2,9,0,8,1,6,5,4,3,10,11,12]⟩,⟨EFLM36Tree.T044.g364,[9,2,7,0,8,3,6,1,4,5,10,11,12]⟩,⟨EFLM36Tree.T046.g378,[9,4,7,2,8,5,0,3,6,1,10,11,12]⟩,⟨EFLM36Tree.T037.g307,[9,0,7,2,8,3,5,4,6,1,10,11,12]⟩,⟨EFLM36Tree.T037.g307,[9,2,7,0,8,3,6,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T048.g396,[9,2,7,1,8,4,6,3,5,0,10,11,12]⟩,⟨EFLM36Tree.T044.g364,[7,0,9,2,8,1,4,3,6,5,10,11,12]⟩,⟨EFLM36Tree.T044.g364,[9,0,7,2,8,3,4,1,6,5,10,11,12]⟩,⟨EFLM36Tree.T044.g365,[7,0,9,2,8,1,4,5,6,3,10,11,12]⟩,⟨EFLM36Tree.T044.g366,[7,0,9,1,8,2,4,3,5,6,10,11,12]⟩,⟨EFLM36Tree.T048.g396,[9,1,7,2,8,4,5,3,6,0,10,11,12]⟩,⟨EFLM36Tree.T037.g307,[7,0,9,2,8,4,5,3,6,1,10,11,12]⟩,⟨EFLM36Tree.T046.g378,[7,4,9,2,8,3,0,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T037.g307,[7,2,9,0,8,4,6,3,5,1,10,11,12]⟩,⟨EFLM36Tree.T048.g396,[7,2,9,1,8,3,6,4,5,0,10,11,12]⟩,⟨EFLM36Tree.T056.g462,[0,8,4,9,1,5,2,6,3,7,10,11,12]⟩,⟨EFLM36Tree.T048.g396,[7,1,9,2,8,3,5,4,6,0,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,false,true,false,false,false,false]] 9 [69,40,36,34,33,32,0,0,0] [2,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N319

namespace EFLM36Bulk.D003N320
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T043.g352,[9,2,7,0,8,5,6,4,1,3,10,11,12]⟩,⟨EFLM36Tree.T043.g351,[9,2,7,0,8,3,6,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T044.g361,[9,1,7,0,8,3,5,4,2,6,10,11,12]⟩,⟨EFLM36Tree.T057.g464,[5,9,0,8,6,1,3,4,2,7,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false]] 9 [69,40,36,35,32,32,0,0,0] [2,1,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N320

namespace EFLM36Bulk.D003N321
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T043.g354,[7,2,9,3,8,0,6,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T043.g353,[7,2,9,3,8,0,6,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T038.g311,[9,0,7,1,8,3,5,4,2,6,10,11,12]⟩,⟨EFLM36Tree.T038.g311,[7,0,9,1,8,4,5,3,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false]] 9 [69,40,37,34,32,32,0,0,0] [2,1,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N321

namespace EFLM36Bulk.D003N322
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T043.g352,[7,2,9,0,8,4,6,5,3,1,10,11,12]⟩,⟨EFLM36Tree.T043.g351,[7,2,9,0,8,4,6,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T057.g464,[0,9,5,8,6,4,3,1,2,7,10,11,12]⟩,⟨EFLM36Tree.T044.g361,[7,1,9,0,8,4,5,3,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] 9 [69,41,36,34,32,32,0,0,0] [2,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N322

namespace EFLM36Bulk.D003N326
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T052.g425,[7,3,9,5,8,0,6,2,1,4,10,11,12]⟩,⟨EFLM36Tree.T056.g459,[2,7,9,8,0,6,1,4,3,5,10,11,12]⟩,⟨EFLM36Tree.T056.g455,[7,2,9,0,8,3,6,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T055.g447,[1,7,9,8,6,5,4,2,3,0,10,11,12]⟩,⟨EFLM36Tree.T051.g420,[1,5,9,8,7,6,2,0,4,3,10,11,12]⟩,⟨EFLM36Tree.T052.g428,[1,5,9,8,7,6,2,3,4,0,10,11,12]⟩,⟨EFLM36Tree.T055.g450,[1,7,9,8,6,5,2,3,4,0,10,11,12]⟩,⟨EFLM36Tree.T051.g422,[2,7,9,8,1,5,3,0,4,6,10,11,12]⟩,⟨EFLM36Tree.T053.g435,[2,7,9,8,1,5,0,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g460,[1,7,9,8,0,5,2,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g457,[1,7,9,8,0,5,4,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false]] 9 [70,40,36,33,33,32,0,0,0] [2,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N326

namespace EFLM36Bulk.D003N327
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g435,[7,2,9,1,8,0,5,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g422,[7,2,9,1,8,3,5,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T056.g460,[7,1,9,0,8,2,5,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g458,[0,5,9,7,8,4,1,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false]] 9 [70,40,37,33,32,32,0,0,0] [2,1,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N327

namespace EFLM36Bulk.D003N328
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T052.g428,[5,1,9,7,8,2,6,0,3,4,10,11,12]⟩,⟨EFLM36Tree.T051.g420,[5,1,9,7,8,2,6,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T055.g450,[7,1,9,6,8,2,5,3,4,0,10,11,12]⟩,⟨EFLM36Tree.T052.g429,[7,0,9,5,8,2,4,1,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false]] 9 [70,41,36,33,32,32,0,0,0] [2,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N328

namespace EFLM36Bulk.D003N329
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T056.g457,[7,1,9,0,8,4,5,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false]] 9 [70,41,37,32,32,32,0,0,0] [2,0,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N329

namespace EFLM36Bulk.D003N330
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T055.g451,[1,7,9,8,2,5,4,3,6,0,10,11,12]⟩,⟨EFLM36Tree.T055.g451,[1,8,9,7,2,5,3,4,6,0,10,11,12]⟩,⟨EFLM36Tree.T053.g432,[2,7,9,8,3,5,0,4,6,1,10,11,12]⟩,⟨EFLM36Tree.T053.g432,[7,2,9,3,8,0,5,6,4,1,10,11,12]⟩,⟨EFLM36Tree.T055.g451,[8,1,9,2,7,3,5,6,4,0,10,11,12]⟩,⟨EFLM36Tree.T055.g451,[8,2,9,1,7,3,6,5,4,0,10,11,12]⟩,⟨EFLM36Tree.T053.g431,[8,2,9,0,7,3,5,4,6,1,10,11,12]⟩,⟨EFLM36Tree.T053.g431,[8,0,9,2,7,3,4,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T055.g452,[2,7,9,8,3,6,1,4,5,0,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false]] 9 [71,40,36,33,32,32,0,0,0] [1,1,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N330

namespace EFLM36Bulk.D003N331
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T055.g452,[7,2,9,3,8,1,6,4,5,0,10,11,12]⟩,⟨EFLM36Tree.T054.g443,[7,1,9,2,8,3,6,0,4,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false]] 9 [71,40,37,32,32,32,0,0,0] [1,1,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N331

namespace EFLM36Bulk.D003N332
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g431,[0,8,9,7,2,4,3,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T057.g469,[1,8,9,7,2,4,5,0,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] 9 [71,41,36,32,32,32,0,0,0] [1,0,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N332
