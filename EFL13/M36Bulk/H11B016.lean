module
public import EFL13.M36Bulk.H10B057
public import EFL13.M36Bulk.H10B058
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T004
public import EFL13.M36Tree.T005
public import EFL13.M36Tree.T006
public import EFL13.M36Tree.T007
public import EFL13.M36Tree.T010
public import EFL13.M36Tree.T011
public import EFL13.M36Tree.T028
public import EFL13.M36Tree.T029
public import EFL13.M36Tree.T030
public import EFL13.M36Tree.T031
public import EFL13.M36Tree.T032
public import EFL13.M36Tree.T034
public import EFL13.M36Tree.T038
public import EFL13.M36Tree.T041
public import EFL13.M36Tree.T042
public import EFL13.M36Tree.T045
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T047
@[expose] public section

namespace EFLM36Bulk.D009N036
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false]] 11 [19,18,11,10,10,9,8,8,0,0,0] [2,3,0,1,1,1,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,true,false,false,true,false,false,false,false],[false,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D009N037.done,EFLM36Bulk.D009N038.done,EFLM36Bulk.D009N039.done,EFLM36Bulk.D009N040.done,EFLM36Bulk.D009N041.done,EFLM36Bulk.D009N042.done,EFLM36Bulk.D009N043.done,EFLM36Bulk.D009N044.done,True.intro⟩
end EFLM36Bulk.D009N036

namespace EFLM36Bulk.D009N045
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T028.g234,[9,7,6,8,3,4,5,1,2,0,10,11,12]⟩,⟨EFLM36Tree.T030.g253,[9,6,7,8,1,2,4,3,0,5,10,11,12]⟩,⟨EFLM36Tree.T028.g232,[9,7,6,8,3,4,2,1,0,5,10,11,12]⟩,⟨EFLM36Tree.T030.g247,[9,7,1,8,3,4,5,6,0,2,10,11,12]⟩,⟨EFLM36Tree.T029.g245,[9,7,1,8,3,4,2,6,0,5,10,11,12]⟩,⟨EFLM36Tree.T031.g260,[9,7,0,8,3,4,2,5,1,6,10,11,12]⟩,⟨EFLM36Tree.T034.g283,[9,7,1,8,2,3,4,6,5,0,10,11,12]⟩,⟨EFLM36Tree.T031.g262,[9,7,0,8,3,4,5,1,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [19,18,11,11,10,8,8,8,0,0,0] [2,3,0,0,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N045

namespace EFLM36Bulk.D009N046
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false]] 11 [19,19,10,10,10,9,8,8,0,0,0] [2,2,1,1,1,1,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D009N047.done,EFLM36Bulk.D009N048.done,EFLM36Bulk.D009N049.done,EFLM36Bulk.D009N050.done,EFLM36Bulk.D009N051.done,EFLM36Bulk.D009N052.done,EFLM36Bulk.D009N057.done,EFLM36Bulk.D009N058.done,True.intro⟩
end EFLM36Bulk.D009N046

namespace EFLM36Bulk.D009N059
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T042.g346,[9,0,7,8,4,6,5,3,1,2,10,11,12]⟩,⟨EFLM36Tree.T042.g346,[9,0,7,8,4,5,6,3,1,2,10,11,12]⟩,⟨EFLM36Tree.T041.g341,[9,1,7,8,5,2,6,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T031.g259,[9,0,7,8,5,1,2,3,4,6,10,11,12]⟩,⟨EFLM36Tree.T042.g344,[9,0,8,7,4,3,5,2,6,1,10,11,12]⟩,⟨EFLM36Tree.T041.g342,[9,1,8,7,5,3,6,2,4,0,10,11,12]⟩,⟨EFLM36Tree.T031.g261,[9,0,8,7,5,4,2,3,1,6,10,11,12]⟩,⟨EFLM36Tree.T031.g262,[9,0,8,7,5,3,4,1,2,6,10,11,12]⟩,⟨EFLM36Tree.T041.g342,[9,1,7,8,5,3,6,0,2,4,10,11,12]⟩,⟨EFLM36Tree.T042.g344,[9,0,7,8,4,3,5,1,2,6,10,11,12]⟩,⟨EFLM36Tree.T031.g261,[9,0,7,8,5,4,2,3,1,6,10,11,12]⟩,⟨EFLM36Tree.T032.g266,[9,0,7,8,5,3,4,1,2,6,10,11,12]⟩,⟨EFLM36Tree.T031.g262,[9,0,7,8,5,3,4,1,2,6,10,11,12]⟩,⟨EFLM36Tree.T038.g318,[9,5,8,0,1,3,4,2,6,7,10,11,12]⟩,⟨EFLM36Tree.T046.g377,[9,0,6,8,4,3,5,2,1,7,10,11,12]⟩,⟨EFLM36Tree.T046.g377,[9,0,8,6,4,3,5,1,2,7,10,11,12]⟩,⟨EFLM36Tree.T046.g377,[9,0,6,8,4,5,3,2,1,7,10,11,12]⟩,⟨EFLM36Tree.T046.g377,[9,0,8,6,4,5,3,1,2,7,10,11,12]⟩,⟨EFLM36Tree.T046.g376,[9,0,6,8,4,1,5,2,3,7,10,11,12]⟩,⟨EFLM36Tree.T045.g370,[9,8,0,4,3,2,5,6,7,1,10,11,12]⟩,⟨EFLM36Tree.T047.g383,[9,6,8,0,2,4,5,3,1,7,10,11,12]⟩,⟨EFLM36Tree.T047.g383,[9,6,0,8,2,4,5,3,1,7,10,11,12]⟩,⟨EFLM36Tree.T045.g369,[9,7,8,1,2,3,5,0,4,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,19,11,10,10,8,8,8,0,0,0] [2,2,0,1,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N059

namespace EFLM36Bulk.D010N003
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,true,false,true,true,true,false,false,false,false,false],[false,false,false,true,true,false,true,false,false,false,false]] 11 [18,18,16,11,11,10,9,0,0,0,0] [3,3,4,0,0,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N003

namespace EFLM36Bulk.D010N004
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,true,false,true,true,true,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false]] 11 [18,18,16,11,11,11,8,0,0,0,0] [3,3,4,0,0,0,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N004

namespace EFLM36Bulk.D010N005
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T010.g93,[8,0,1,6,7,4,2,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T010.g93,[8,0,6,1,7,4,2,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T010.g91,[8,6,5,0,7,3,1,4,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,true,true,false,false,false,false,false],[false,false,true,true,false,false,true,false,false,false,false]] 11 [18,18,17,11,10,10,9,0,0,0,0] [3,3,3,0,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N005

namespace EFLM36Bulk.D010N006
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T010.g89,[8,6,0,4,7,1,2,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T010.g92,[8,6,5,0,7,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T010.g92,[8,6,0,5,7,2,3,4,1,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,true,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false]] 11 [18,18,17,11,11,10,8,0,0,0,0] [3,3,3,0,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N006

namespace EFLM36Bulk.D010N007
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T005.g47,[8,6,0,5,7,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T004.g42,[8,6,0,5,7,3,1,4,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,true,true,false,false,false,false,false],[true,false,false,true,false,false,true,false,false,false,false]] 11 [19,18,16,11,10,10,9,0,0,0,0] [2,3,4,0,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N007

namespace EFLM36Bulk.D010N008
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T004.g43,[8,6,0,5,7,2,3,4,1,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,true,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [19,18,16,11,11,10,8,0,0,0,0] [2,3,4,0,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N008

namespace EFLM36Bulk.D010N009
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T010.g89,[8,0,4,6,7,1,2,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T010.g93,[8,1,6,0,7,2,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T010.g92,[8,5,0,6,7,4,2,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T006.g59,[8,0,6,1,7,5,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T005.g48,[8,0,6,1,7,2,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T006.g61,[8,0,6,1,7,2,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T005.g47,[8,5,0,6,7,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T004.g43,[8,5,0,6,7,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T007.g68,[8,1,5,2,7,3,0,4,6,9,10,11,12]⟩,⟨EFLM36Tree.T007.g63,[8,5,1,6,7,3,0,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T011.g94,[8,1,5,0,7,4,3,2,6,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,true,true,false,false,false,false,false],[true,false,true,false,false,false,true,false,false,false,false]] 11 [19,18,17,10,10,10,9,0,0,0,0] [2,3,3,1,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N009

namespace EFLM36Bulk.D010N010
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T010.g93,[8,6,1,0,7,2,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T010.g92,[8,0,5,6,7,4,2,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T010.g91,[8,5,0,6,7,1,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T006.g59,[8,1,6,0,7,5,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T007.g62,[8,0,6,1,7,4,5,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T006.g61,[8,1,6,0,7,5,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T004.g42,[8,5,0,6,7,1,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T007.g63,[8,6,1,5,7,3,0,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T011.g94,[8,0,5,1,7,4,3,2,6,9,10,11,12]⟩,⟨EFLM36Tree.T007.g64,[8,5,1,6,7,2,3,4,0,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,true,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [19,18,17,11,10,10,8,0,0,0,0] [2,3,3,0,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N010
