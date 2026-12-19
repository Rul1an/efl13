module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T023
public import EFL13.M36Tree.T026
public import EFL13.M36Tree.T028
public import EFL13.M36Tree.T029
public import EFL13.M36Tree.T030
public import EFL13.M36Tree.T031
public import EFL13.M36Tree.T032
public import EFL13.M36Tree.T033
public import EFL13.M36Tree.T034
public import EFL13.M36Tree.T040
public import EFL13.M36Tree.T041
public import EFL13.M36Tree.T042
@[expose] public section

namespace EFLM36Bulk.D009N017
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T026.g220,[9,0,7,8,2,3,4,6,5,1,10,11,12]⟩,⟨EFLM36Tree.T023.g196,[9,0,7,8,2,3,4,5,6,1,10,11,12]⟩]
theorem done : Node [[true,true,false,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [34,21,21,20,20,18,16,0,0,0] [3,0,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N017

namespace EFLM36Bulk.D009N018
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g334,[9,7,0,8,1,5,2,6,3,4,10,11,12]⟩,⟨EFLM36Tree.T028.g237,[9,1,6,8,4,3,0,5,7,2,10,11,12]⟩,⟨EFLM36Tree.T028.g237,[9,1,6,8,4,0,5,3,7,2,10,11,12]⟩,⟨EFLM36Tree.T028.g237,[9,6,1,8,4,3,0,5,2,7,10,11,12]⟩,⟨EFLM36Tree.T028.g237,[9,6,1,8,4,0,5,3,2,7,10,11,12]⟩,⟨EFLM36Tree.T034.g279,[9,6,1,8,3,4,2,5,0,7,10,11,12]⟩,⟨EFLM36Tree.T034.g279,[9,6,1,8,3,4,5,2,0,7,10,11,12]⟩,⟨EFLM36Tree.T030.g248,[9,6,1,8,3,4,0,5,2,7,10,11,12]⟩]
theorem done : Node [[true,true,false,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,false,false,false,false,false,true,false,false,false]] 10 [35,20,20,20,20,18,17,0,0,0] [2,1,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N018

namespace EFLM36Bulk.D009N019
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g333,[9,0,4,8,3,5,2,6,7,1,10,11,12]⟩,⟨EFLM36Tree.T040.g333,[9,0,4,8,3,2,6,5,7,1,10,11,12]⟩,⟨EFLM36Tree.T033.g273,[9,0,5,8,3,4,1,2,6,7,10,11,12]⟩]
theorem done : Node [[true,true,false,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,false,false,false,false,true,false,false,false,false]] 10 [35,20,20,20,20,19,16,0,0,0] [2,1,1,1,1,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N019

namespace EFLM36Bulk.D009N020
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T041.g336,[9,7,0,8,4,5,2,6,3,1,10,11,12]⟩,⟨EFLM36Tree.T041.g336,[9,7,0,8,4,2,6,5,3,1,10,11,12]⟩,⟨EFLM36Tree.T029.g239,[9,1,6,8,2,4,5,3,7,0,10,11,12]⟩,⟨EFLM36Tree.T029.g239,[9,1,6,8,2,4,3,5,7,0,10,11,12]⟩,⟨EFLM36Tree.T028.g236,[9,1,6,8,2,4,0,5,7,3,10,11,12]⟩,⟨EFLM36Tree.T033.g278,[9,6,0,8,5,4,2,3,1,7,10,11,12]⟩,⟨EFLM36Tree.T034.g281,[9,6,0,8,5,3,4,2,1,7,10,11,12]⟩]
theorem done : Node [[true,true,false,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [35,21,20,20,20,18,16,0,0,0] [2,0,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N020

namespace EFLM36Bulk.D009N028
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T029.g240,[9,6,7,8,4,0,5,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T032.g264,[9,7,6,8,3,4,5,1,0,2,10,11,12]⟩,⟨EFLM36Tree.T032.g264,[9,6,7,8,3,4,5,1,2,0,10,11,12]⟩,⟨EFLM36Tree.T034.g285,[9,7,0,8,2,3,4,5,1,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,true,false,true,false,false,false]] 10 [36,20,20,20,19,18,17,0,0,0] [3,1,1,1,0,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N028

namespace EFLM36Bulk.D009N029
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T030.g250,[9,6,7,8,3,4,5,1,2,0,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [36,20,20,20,19,19,16,0,0,0] [3,1,1,1,0,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N029

namespace EFLM36Bulk.D009N030
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T028.g231,[9,6,7,8,4,0,5,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T031.g255,[9,7,6,8,2,4,5,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T031.g256,[9,6,7,8,3,4,5,1,2,0,10,11,12]⟩,⟨EFLM36Tree.T030.g252,[9,7,6,8,2,3,4,0,5,1,10,11,12]⟩,⟨EFLM36Tree.T034.g286,[9,7,0,8,5,3,4,2,1,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,true,false,false,false,false,true,false,false,false]] 10 [36,21,20,20,18,18,17,0,0,0] [3,0,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N030

namespace EFLM36Bulk.D009N031
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T029.g242,[9,6,7,8,3,4,5,1,2,0,10,11,12]⟩,⟨EFLM36Tree.T032.g263,[9,7,6,8,2,3,4,1,0,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,true,false,false,true,false,false,false,false,false]] 10 [36,21,20,20,19,18,16,0,0,0] [3,0,1,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N031

namespace EFLM36Bulk.D009N032
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T028.g234,[9,6,7,8,3,4,5,1,2,0,10,11,12]⟩,⟨EFLM36Tree.T030.g253,[9,7,6,8,1,2,4,3,0,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [36,21,21,20,18,18,16,0,0,0] [3,0,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N032

namespace EFLM36Bulk.D009N033
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T041.g339,[9,8,0,7,5,2,6,3,1,4,10,11,12]⟩,⟨EFLM36Tree.T041.g339,[9,8,0,7,2,6,5,3,1,4,10,11,12]⟩,⟨EFLM36Tree.T029.g243,[9,7,1,8,2,0,5,3,4,6,10,11,12]⟩,⟨EFLM36Tree.T029.g243,[9,7,1,8,0,5,2,3,4,6,10,11,12]⟩,⟨EFLM36Tree.T041.g340,[9,8,0,7,3,5,6,1,2,4,10,11,12]⟩,⟨EFLM36Tree.T041.g338,[9,8,0,7,3,2,6,1,5,4,10,11,12]⟩,⟨EFLM36Tree.T029.g246,[9,8,1,7,4,2,5,3,0,6,10,11,12]⟩,⟨EFLM36Tree.T029.g246,[9,8,1,7,4,5,2,3,0,6,10,11,12]⟩,⟨EFLM36Tree.T029.g244,[9,8,1,7,4,0,5,3,2,6,10,11,12]⟩,⟨EFLM36Tree.T029.g245,[9,8,1,7,3,4,2,0,5,6,10,11,12]⟩,⟨EFLM36Tree.T030.g247,[9,8,1,7,3,4,5,0,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,false,false,false,true,false,false,false]] 10 [37,20,20,20,18,18,17,0,0,0] [2,1,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N033

namespace EFLM36Bulk.D009N034
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T041.g339,[9,7,0,8,5,2,6,4,3,1,10,11,12]⟩,⟨EFLM36Tree.T041.g339,[9,7,0,8,2,6,5,4,3,1,10,11,12]⟩,⟨EFLM36Tree.T042.g345,[9,8,0,7,3,5,6,4,2,1,10,11,12]⟩,⟨EFLM36Tree.T042.g345,[9,8,0,7,3,6,5,4,2,1,10,11,12]⟩,⟨EFLM36Tree.T042.g343,[9,8,0,7,3,2,6,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T031.g257,[9,7,0,8,4,1,2,5,3,6,10,11,12]⟩,⟨EFLM36Tree.T031.g260,[9,8,0,7,3,4,2,5,1,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [37,20,20,20,19,18,16,0,0,0] [2,1,1,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N034

namespace EFLM36Bulk.D009N035
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T042.g346,[9,7,0,8,4,6,5,3,1,2,10,11,12]⟩,⟨EFLM36Tree.T042.g346,[9,7,0,8,4,5,6,3,1,2,10,11,12]⟩,⟨EFLM36Tree.T041.g341,[9,7,1,8,5,2,6,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T031.g259,[9,7,0,8,5,1,2,3,4,6,10,11,12]⟩,⟨EFLM36Tree.T042.g344,[9,8,0,7,4,3,5,2,6,1,10,11,12]⟩,⟨EFLM36Tree.T041.g342,[9,8,1,7,5,3,6,2,4,0,10,11,12]⟩,⟨EFLM36Tree.T031.g261,[9,8,0,7,5,4,2,3,1,6,10,11,12]⟩,⟨EFLM36Tree.T031.g262,[9,8,0,7,5,3,4,1,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [37,21,20,20,18,18,16,0,0,0] [2,0,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N035
