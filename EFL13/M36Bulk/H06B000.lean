module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T147
public import EFL13.M36Tree.T153
public import EFL13.M36Tree.T155
@[expose] public section

namespace EFLM36Bulk.D000N019
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1185,[11,12,1,3,0,7,5,6,4,2,8,9,10]⟩,⟨EFLM36Tree.T147.g1185,[11,12,1,3,0,7,5,6,2,4,8,9,10]⟩,⟨EFLM36Tree.T155.g1249,[12,11,6,3,2,8,4,5,1,7,0,9,10]⟩,⟨EFLM36Tree.T147.g1185,[11,12,1,3,0,7,5,4,6,2,8,9,10]⟩,⟨EFLM36Tree.T147.g1185,[11,12,1,3,0,7,5,4,2,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,3,4,1,7,6,5,2,8,9,10,0]⟩,⟨EFLM36Tree.T147.g1185,[11,12,1,3,0,7,5,2,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1185,[11,12,1,3,0,7,5,2,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,4,3,1,7,6,5,2,8,10,9,0]⟩,⟨EFLM36Tree.T155.g1249,[12,11,6,3,2,8,4,1,7,5,0,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,3,4,1,7,6,2,8,5,9,10,0]⟩,⟨EFLM36Tree.T155.g1250,[11,12,4,3,1,7,6,2,8,5,10,9,0]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[true,false,false,false,false,false,false,false],[false,false,false,false,false,false,false],[false,false,false,false,false,true]] 6 [288,288,288,272,264,257] [1,1,1,1,1,1] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N019

namespace EFLM36Bulk.D000N020
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1185,[11,12,1,3,0,7,4,5,6,2,8,9,10]⟩,⟨EFLM36Tree.T147.g1185,[11,12,1,3,0,7,4,5,2,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,3,4,1,7,5,6,2,8,9,10,0]⟩,⟨EFLM36Tree.T147.g1185,[11,12,1,3,0,7,4,2,5,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,3,4,1,7,5,2,8,6,9,10,0]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[true,false,false,false,false,false,false,false],[false,false,false,false,false,false,false],[false,false,false,false,true,false]] 6 [288,288,288,272,265,256] [1,1,1,1,0,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N020

namespace EFLM36Bulk.D000N021
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1185,[11,12,1,3,0,7,2,5,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1185,[11,12,1,3,0,7,2,5,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,4,3,1,7,5,6,2,8,10,9,0]⟩,⟨EFLM36Tree.T147.g1185,[11,12,1,3,0,7,2,4,5,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,4,3,1,7,5,2,8,6,10,9,0]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[true,false,false,false,false,false,false,false],[false,false,false,false,false,false,false],[false,false,false,true,false,false]] 6 [288,288,288,273,264,256] [1,1,1,0,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N021

namespace EFLM36Bulk.D000N022
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T155.g1249,[12,11,6,3,2,8,1,7,4,5,0,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,3,4,1,7,2,8,6,5,9,10,0]⟩,⟨EFLM36Tree.T155.g1250,[11,12,4,3,1,7,2,8,6,5,10,9,0]⟩,⟨EFLM36Tree.T155.g1250,[11,12,3,4,1,7,2,8,5,6,9,10,0]⟩,⟨EFLM36Tree.T155.g1250,[11,12,4,3,1,7,2,8,5,6,10,9,0]⟩,⟨EFLM36Tree.T153.g1234,[12,11,4,5,2,8,0,6,1,7,9,10,3]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,false,false,false,false,false,false,true,false],[true,false,false,false,false,false,false,false],[false,false,false,false,false,false,false],[true,false,false,false,false,false]] 6 [289,288,288,272,264,256] [0,1,1,1,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N022

namespace EFLM36Bulk.D000N039
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1185,[11,12,1,0,7,3,5,6,4,2,8,9,10]⟩,⟨EFLM36Tree.T147.g1185,[11,12,1,0,7,3,5,6,2,4,8,9,10]⟩,⟨EFLM36Tree.T155.g1249,[12,11,6,2,8,3,4,5,1,7,0,9,10]⟩,⟨EFLM36Tree.T147.g1185,[11,12,1,0,7,3,5,4,6,2,8,9,10]⟩,⟨EFLM36Tree.T147.g1185,[11,12,1,0,7,3,5,4,2,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,3,1,7,4,6,5,2,8,9,10,0]⟩,⟨EFLM36Tree.T147.g1185,[11,12,1,0,7,3,5,2,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1185,[11,12,1,0,7,3,5,2,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,4,1,7,3,6,5,2,8,10,9,0]⟩,⟨EFLM36Tree.T155.g1249,[12,11,6,2,8,3,4,1,7,5,0,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,3,1,7,4,6,2,8,5,9,10,0]⟩,⟨EFLM36Tree.T155.g1250,[11,12,4,1,7,3,6,2,8,5,10,9,0]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false],[false,false,false,false,false,true]] 6 [288,288,288,272,258,257] [1,1,1,1,1,1] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N039

namespace EFLM36Bulk.D000N040
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1185,[11,12,1,0,7,3,4,5,6,2,8,9,10]⟩,⟨EFLM36Tree.T147.g1185,[11,12,1,0,7,3,4,5,2,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,3,1,7,4,5,6,2,8,9,10,0]⟩,⟨EFLM36Tree.T147.g1185,[11,12,1,0,7,3,4,2,5,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,3,1,7,4,5,2,8,6,9,10,0]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false],[false,false,false,false,true,false]] 6 [288,288,288,272,259,256] [1,1,1,1,0,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N040

namespace EFLM36Bulk.D000N041
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1185,[11,12,1,0,7,3,2,5,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1185,[11,12,1,0,7,3,2,5,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,4,1,7,3,5,6,2,8,10,9,0]⟩,⟨EFLM36Tree.T147.g1185,[11,12,1,0,7,3,2,4,5,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,4,1,7,3,5,2,8,6,10,9,0]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false],[false,false,false,true,false,false]] 6 [288,288,288,273,258,256] [1,1,1,0,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N041

namespace EFLM36Bulk.D000N042
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T155.g1249,[12,11,6,2,8,3,1,7,4,5,0,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,3,1,7,4,2,8,6,5,9,10,0]⟩,⟨EFLM36Tree.T155.g1250,[11,12,4,1,7,3,2,8,6,5,10,9,0]⟩,⟨EFLM36Tree.T155.g1250,[11,12,3,1,7,4,2,8,5,6,9,10,0]⟩,⟨EFLM36Tree.T155.g1250,[11,12,4,1,7,3,2,8,5,6,10,9,0]⟩,⟨EFLM36Tree.T153.g1234,[12,11,4,2,8,5,0,6,1,7,9,10,3]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false],[true,false,false,false,false,false]] 6 [289,288,288,272,258,256] [0,1,1,1,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N042

namespace EFLM36Bulk.D000N061
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1185,[11,12,0,7,1,3,5,6,4,2,8,9,10]⟩,⟨EFLM36Tree.T147.g1185,[11,12,0,7,1,3,5,6,2,4,8,9,10]⟩,⟨EFLM36Tree.T155.g1249,[12,11,2,8,6,3,4,5,1,7,0,9,10]⟩,⟨EFLM36Tree.T147.g1185,[11,12,0,7,1,3,5,4,6,2,8,9,10]⟩,⟨EFLM36Tree.T147.g1185,[11,12,0,7,1,3,5,4,2,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,1,7,3,4,6,5,2,8,9,10,0]⟩,⟨EFLM36Tree.T147.g1185,[11,12,0,7,1,3,5,2,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1185,[11,12,0,7,1,3,5,2,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,1,7,4,3,6,5,2,8,10,9,0]⟩,⟨EFLM36Tree.T155.g1249,[12,11,2,8,6,3,4,1,7,5,0,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,1,7,3,4,6,2,8,5,9,10,0]⟩,⟨EFLM36Tree.T155.g1250,[11,12,1,7,4,3,6,2,8,5,10,9,0]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[false,false,false,false,false,true]] 6 [288,288,288,260,258,257] [1,1,1,1,1,1] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N061

namespace EFLM36Bulk.D000N062
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1185,[11,12,0,7,1,3,4,5,6,2,8,9,10]⟩,⟨EFLM36Tree.T147.g1185,[11,12,0,7,1,3,4,5,2,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,1,7,3,4,5,6,2,8,9,10,0]⟩,⟨EFLM36Tree.T147.g1185,[11,12,0,7,1,3,4,2,5,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,1,7,3,4,5,2,8,6,9,10,0]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[false,false,false,false,true,false]] 6 [288,288,288,260,259,256] [1,1,1,1,0,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N062

namespace EFLM36Bulk.D000N063
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T147.g1185,[11,12,0,7,1,3,2,5,6,4,8,9,10]⟩,⟨EFLM36Tree.T147.g1185,[11,12,0,7,1,3,2,5,4,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,1,7,4,3,5,6,2,8,10,9,0]⟩,⟨EFLM36Tree.T147.g1185,[11,12,0,7,1,3,2,4,5,6,8,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,1,7,4,3,5,2,8,6,10,9,0]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[false,false,false,true,false,false]] 6 [288,288,288,261,258,256] [1,1,1,0,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N063

namespace EFLM36Bulk.D000N064
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T155.g1249,[12,11,2,8,6,3,1,7,4,5,0,9,10]⟩,⟨EFLM36Tree.T155.g1250,[11,12,1,7,3,4,2,8,6,5,9,10,0]⟩,⟨EFLM36Tree.T155.g1250,[11,12,1,7,4,3,2,8,6,5,10,9,0]⟩,⟨EFLM36Tree.T155.g1250,[11,12,1,7,3,4,2,8,5,6,9,10,0]⟩,⟨EFLM36Tree.T155.g1250,[11,12,1,7,4,3,2,8,5,6,10,9,0]⟩,⟨EFLM36Tree.T153.g1234,[12,11,2,8,4,5,0,6,1,7,9,10,3]⟩]
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false],[true,false,false,false,false,false]] 6 [289,288,288,260,258,256] [0,1,1,1,1,2] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D000N064
