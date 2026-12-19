module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T000
public import EFL13.M36Tree.T001
public import EFL13.M36Tree.T005
public import EFL13.M36Tree.T007
public import EFL13.M36Tree.T008
public import EFL13.M36Tree.T009
public import EFL13.M36Tree.T011
public import EFL13.M36Tree.T014
@[expose] public section

namespace EFLM36Bulk.D010N029
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T011.g96,[8,5,6,0,7,2,3,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T007.g69,[8,5,6,1,7,3,4,2,0,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [39,36,20,20,19,16,0,0,0,0] [1,3,1,1,0,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N029

namespace EFLM36Bulk.D010N030
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T011.g95,[8,5,0,6,7,4,3,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T007.g67,[8,5,6,1,7,3,4,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T009.g79,[8,6,5,1,7,2,3,0,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [39,36,21,20,18,16,0,0,0,0] [1,3,0,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N030

namespace EFLM36Bulk.D010N031
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T007.g65,[8,5,1,6,7,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T009.g80,[8,6,1,5,7,3,4,0,2,9,10,11,12]⟩,⟨EFLM36Tree.T009.g80,[8,5,1,6,7,3,4,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T011.g97,[8,6,4,0,7,2,3,1,5,9,10,11,12]⟩,⟨EFLM36Tree.T007.g69,[8,5,1,6,7,3,4,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T007.g67,[8,5,1,6,7,3,4,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T009.g79,[8,6,1,5,7,2,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T014.g119,[8,6,0,3,7,5,4,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T014.g119,[8,6,0,3,7,4,5,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T014.g118,[8,6,0,3,7,2,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T008.g77,[8,6,0,4,7,1,2,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T009.g78,[8,7,0,4,6,3,2,1,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [39,37,20,20,18,16,0,0,0,0] [1,2,1,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N031

namespace EFLM36Bulk.D010N034
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T005.g50,[8,0,5,7,6,3,4,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T005.g49,[8,0,7,5,6,2,4,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T005.g50,[8,0,5,6,7,3,4,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T007.g65,[8,1,7,5,6,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T007.g67,[8,1,7,5,6,3,4,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T007.g67,[8,1,7,6,5,3,4,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T007.g66,[8,1,7,5,6,2,3,0,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [38,38,20,20,17,17,0,0,0,0] [2,2,1,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N034

namespace EFLM36Bulk.D010N035
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T005.g49,[8,0,5,7,6,2,4,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T005.g49,[8,0,5,6,7,2,4,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T007.g69,[8,1,7,5,6,3,4,0,2,9,10,11,12]⟩,⟨EFLM36Tree.T009.g80,[8,1,7,6,5,3,4,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T009.g79,[8,1,7,6,5,3,2,4,0,9,10,11,12]⟩,⟨EFLM36Tree.T009.g80,[8,1,7,5,6,3,4,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T009.g79,[8,1,7,5,6,3,2,4,0,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false]] 10 [38,38,21,20,17,16,0,0,0,0] [2,2,0,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N035

namespace EFLM36Bulk.D010N036
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T005.g50,[8,0,6,5,7,3,4,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T011.g97,[8,4,7,6,0,2,3,1,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [38,38,21,21,16,16,0,0,0,0] [2,2,0,0,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N036

namespace EFLM36Bulk.D010N037
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T007.g65,[8,1,5,6,7,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T009.g80,[8,1,6,5,7,3,4,0,2,9,10,11,12]⟩,⟨EFLM36Tree.T009.g80,[8,1,5,6,7,3,4,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T011.g97,[8,4,6,0,7,2,3,1,5,9,10,11,12]⟩,⟨EFLM36Tree.T007.g69,[8,1,5,6,7,3,4,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T007.g67,[8,1,5,6,7,3,4,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T009.g79,[8,1,6,5,7,2,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T014.g119,[8,0,6,3,7,5,4,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T014.g119,[8,0,6,3,7,4,5,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T014.g118,[8,0,6,3,7,2,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T008.g77,[8,0,6,4,7,1,2,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T009.g78,[8,0,7,4,6,3,2,1,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [39,38,20,20,17,16,0,0,0,0] [1,2,1,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N037

namespace EFLM36Bulk.D010N038
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T007.g67,[8,1,6,5,7,3,4,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T009.g79,[8,1,5,6,7,2,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T007.g66,[8,1,5,6,7,2,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g78,[8,0,6,4,7,3,2,1,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [39,38,21,20,16,16,0,0,0,0] [1,2,0,1,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N038

namespace EFLM36Bulk.D010N039
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T014.g119,[8,0,3,6,7,5,4,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T014.g119,[8,0,3,6,7,4,5,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T014.g118,[8,0,3,6,7,2,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T008.g77,[8,0,4,6,7,1,2,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T009.g78,[8,0,4,7,6,3,2,1,5,9,10,11,12]⟩,⟨EFLM36Tree.T009.g78,[8,0,4,6,7,3,2,1,5,9,10,11,12]⟩,⟨EFLM36Tree.T014.g124,[8,0,3,5,7,2,4,6,1,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [39,39,20,20,16,16,0,0,0,0] [1,1,1,1,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N039

namespace EFLM36Bulk.D011N007
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T001.g18,[7,1,6,4,5,0,2,3,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [38,38,36,21,17,0,0,0,0,0] [2,2,3,0,1,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D011N007

namespace EFLM36Bulk.D011N008
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T000.g9,[7,0,4,5,6,1,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T000.g9,[7,0,4,6,5,1,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g20,[7,1,5,6,4,0,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g19,[7,4,0,6,1,5,2,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g20,[7,1,5,4,6,0,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g19,[7,4,0,1,6,5,2,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g13,[7,1,6,4,5,2,3,0,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false]] 10 [38,38,37,20,17,0,0,0,0,0] [2,2,2,1,1,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D011N008

namespace EFLM36Bulk.D011N009
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T000.g9,[7,0,6,4,5,1,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g20,[7,4,0,6,1,5,3,2,8,9,10,11,12]⟩,⟨EFLM36Tree.T001.g20,[7,4,0,1,6,5,3,2,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [38,38,37,21,16,0,0,0,0,0] [2,2,2,0,2,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D011N009
