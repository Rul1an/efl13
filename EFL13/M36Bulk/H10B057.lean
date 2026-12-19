module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T028
public import EFL13.M36Tree.T029
public import EFL13.M36Tree.T030
public import EFL13.M36Tree.T031
public import EFL13.M36Tree.T032
public import EFL13.M36Tree.T034
public import EFL13.M36Tree.T041
public import EFL13.M36Tree.T042
@[expose] public section

namespace EFLM36Bulk.D009N037
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T028.g231,[9,7,6,8,4,0,5,3,1,2,10,11,12]⟩,⟨EFLM36Tree.T031.g256,[9,7,6,8,3,4,5,0,1,2,10,11,12]⟩,⟨EFLM36Tree.T031.g255,[9,6,7,8,2,4,5,1,3,0,10,11,12]⟩,⟨EFLM36Tree.T034.g286,[9,0,7,8,5,3,4,6,2,1,10,11,12]⟩,⟨EFLM36Tree.T030.g252,[9,6,7,8,2,3,4,1,0,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,true,false,false,false]] 10 [36,22,20,20,18,17,17,0,0,0] [3,0,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N037

namespace EFLM36Bulk.D009N038
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T029.g242,[9,7,6,8,3,4,5,1,2,0,10,11,12]⟩,⟨EFLM36Tree.T032.g263,[9,6,7,8,2,3,4,1,0,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [36,22,20,20,19,17,16,0,0,0] [3,0,1,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N038

namespace EFLM36Bulk.D009N039
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T028.g233,[9,6,7,8,2,4,5,1,3,0,10,11,12]⟩,⟨EFLM36Tree.T030.g254,[9,7,6,8,3,2,4,0,1,5,10,11,12]⟩,⟨EFLM36Tree.T030.g254,[9,6,7,8,2,3,4,1,0,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,false,true,false,false,true,false,false,false,false]] 10 [36,22,21,20,18,17,16,0,0,0] [3,0,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N039

namespace EFLM36Bulk.D009N040
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T029.g241,[9,6,7,8,2,3,4,1,0,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false]] 10 [36,22,21,20,19,16,16,0,0,0] [3,0,0,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N040

namespace EFLM36Bulk.D009N041
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T028.g232,[9,6,7,8,2,3,4,1,0,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [36,22,21,21,18,16,16,0,0,0] [3,0,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N041

namespace EFLM36Bulk.D009N042
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T042.g345,[9,7,0,8,3,6,5,1,4,2,10,11,12]⟩,⟨EFLM36Tree.T042.g345,[9,7,0,8,3,5,6,1,4,2,10,11,12]⟩,⟨EFLM36Tree.T042.g343,[9,7,0,8,3,2,6,1,4,5,10,11,12]⟩,⟨EFLM36Tree.T029.g246,[9,7,1,8,4,5,2,3,6,0,10,11,12]⟩,⟨EFLM36Tree.T029.g246,[9,7,1,8,4,2,5,3,6,0,10,11,12]⟩,⟨EFLM36Tree.T029.g244,[9,7,1,8,4,0,5,3,6,2,10,11,12]⟩,⟨EFLM36Tree.T031.g257,[9,8,0,7,4,1,2,3,5,6,10,11,12]⟩,⟨EFLM36Tree.T030.g251,[9,7,1,8,3,4,5,2,6,0,10,11,12]⟩,⟨EFLM36Tree.T032.g265,[9,7,1,8,3,4,2,0,6,5,10,11,12]⟩,⟨EFLM36Tree.T030.g251,[9,8,1,7,4,3,5,0,6,2,10,11,12]⟩,⟨EFLM36Tree.T031.g258,[9,8,0,7,4,3,2,1,5,6,10,11,12]⟩,⟨EFLM36Tree.T034.g284,[9,7,1,8,3,4,5,2,6,0,10,11,12]⟩,⟨EFLM36Tree.T034.g283,[9,8,1,7,4,2,3,5,6,0,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false]] 10 [37,22,20,20,18,17,16,0,0,0] [2,0,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N042

namespace EFLM36Bulk.D009N043
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T041.g340,[9,7,0,8,3,5,6,4,1,2,10,11,12]⟩,⟨EFLM36Tree.T041.g338,[9,7,0,8,3,2,6,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T031.g258,[9,7,0,8,3,4,2,5,1,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [37,22,20,20,19,16,16,0,0,0] [2,0,1,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N043

namespace EFLM36Bulk.D009N044
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T041.g342,[9,7,1,8,3,5,6,0,2,4,10,11,12]⟩,⟨EFLM36Tree.T042.g344,[9,7,0,8,3,4,5,1,2,6,10,11,12]⟩,⟨EFLM36Tree.T031.g261,[9,7,0,8,4,5,2,3,1,6,10,11,12]⟩,⟨EFLM36Tree.T032.g266,[9,7,0,8,3,5,4,1,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [37,22,21,20,18,16,16,0,0,0] [2,0,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N044

namespace EFLM36Bulk.D009N047
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T029.g243,[9,1,7,8,2,0,5,6,3,4,10,11,12]⟩,⟨EFLM36Tree.T029.g243,[9,1,7,8,0,5,2,6,3,4,10,11,12]⟩,⟨EFLM36Tree.T041.g339,[9,0,8,7,5,2,6,4,3,1,10,11,12]⟩,⟨EFLM36Tree.T041.g339,[9,0,8,7,2,6,5,4,3,1,10,11,12]⟩,⟨EFLM36Tree.T029.g246,[9,1,8,7,4,5,2,6,3,0,10,11,12]⟩,⟨EFLM36Tree.T029.g246,[9,1,8,7,4,2,5,6,3,0,10,11,12]⟩,⟨EFLM36Tree.T029.g244,[9,1,8,7,4,0,5,6,3,2,10,11,12]⟩,⟨EFLM36Tree.T041.g340,[9,0,8,7,3,5,6,4,1,2,10,11,12]⟩,⟨EFLM36Tree.T041.g338,[9,0,8,7,3,2,6,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T030.g247,[9,1,8,7,3,4,5,6,0,2,10,11,12]⟩,⟨EFLM36Tree.T029.g245,[9,1,8,7,3,4,2,6,0,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,true,false,false,false]] 10 [38,20,20,20,18,17,17,0,0,0] [2,1,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N047

namespace EFLM36Bulk.D009N048
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T041.g339,[9,0,7,8,5,2,6,4,3,1,10,11,12]⟩,⟨EFLM36Tree.T041.g339,[9,0,7,8,2,6,5,4,3,1,10,11,12]⟩,⟨EFLM36Tree.T042.g345,[9,0,8,7,3,5,6,4,2,1,10,11,12]⟩,⟨EFLM36Tree.T042.g345,[9,0,8,7,3,6,5,4,2,1,10,11,12]⟩,⟨EFLM36Tree.T042.g343,[9,0,8,7,3,2,6,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T031.g257,[9,0,7,8,4,1,2,5,3,6,10,11,12]⟩,⟨EFLM36Tree.T031.g260,[9,0,8,7,3,4,2,5,1,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [38,20,20,20,19,17,16,0,0,0] [2,1,1,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N048

namespace EFLM36Bulk.D009N049
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T029.g246,[9,1,7,8,4,5,2,6,3,0,10,11,12]⟩,⟨EFLM36Tree.T029.g246,[9,1,7,8,4,2,5,6,3,0,10,11,12]⟩,⟨EFLM36Tree.T029.g244,[9,1,7,8,4,0,5,6,3,2,10,11,12]⟩,⟨EFLM36Tree.T042.g345,[9,0,7,8,3,6,5,4,1,2,10,11,12]⟩,⟨EFLM36Tree.T042.g345,[9,0,7,8,3,5,6,4,1,2,10,11,12]⟩,⟨EFLM36Tree.T042.g343,[9,0,7,8,3,2,6,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T031.g257,[9,0,8,7,4,1,2,5,3,6,10,11,12]⟩,⟨EFLM36Tree.T030.g251,[9,1,7,8,3,4,5,6,2,0,10,11,12]⟩,⟨EFLM36Tree.T030.g251,[9,1,8,7,4,3,5,6,0,2,10,11,12]⟩,⟨EFLM36Tree.T032.g265,[9,1,7,8,3,4,2,6,0,5,10,11,12]⟩,⟨EFLM36Tree.T034.g284,[9,1,7,8,3,4,5,6,2,0,10,11,12]⟩,⟨EFLM36Tree.T031.g258,[9,0,8,7,4,3,2,5,1,6,10,11,12]⟩,⟨EFLM36Tree.T034.g283,[9,1,8,7,4,2,3,6,5,0,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false]] 10 [38,21,20,20,18,17,16,0,0,0] [2,0,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N049

namespace EFLM36Bulk.D009N050
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T041.g340,[9,0,7,8,3,5,6,4,1,2,10,11,12]⟩,⟨EFLM36Tree.T041.g338,[9,0,7,8,3,2,6,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T031.g258,[9,0,7,8,3,4,2,5,1,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false]] 10 [38,21,20,20,19,16,16,0,0,0] [2,0,1,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N050
