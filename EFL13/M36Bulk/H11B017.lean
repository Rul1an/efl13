module
public import EFL13.M36Bulk.H10B058
public import EFL13.M36Bulk.H10B059
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T001
public import EFL13.M36Tree.T004
public import EFL13.M36Tree.T005
public import EFL13.M36Tree.T006
public import EFL13.M36Tree.T007
public import EFL13.M36Tree.T008
public import EFL13.M36Tree.T009
public import EFL13.M36Tree.T010
public import EFL13.M36Tree.T011
public import EFL13.M36Tree.T013
public import EFL13.M36Tree.T014
@[expose] public section

namespace EFLM36Bulk.D010N011
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T006.g59,[8,6,0,1,7,5,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T006.g59,[8,6,1,0,7,5,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T007.g62,[8,6,0,1,7,4,5,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T005.g46,[8,5,6,0,7,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T004.g41,[8,5,6,0,7,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T005.g46,[8,5,0,6,7,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T004.g41,[8,5,0,6,7,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T006.g56,[8,6,0,4,7,3,1,5,2,9,10,11,12]⟩,⟨EFLM36Tree.T006.g58,[8,6,0,4,7,2,3,5,1,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false]] 11 [19,19,16,10,10,10,9,0,0,0,0] [2,2,4,1,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N011

namespace EFLM36Bulk.D010N012
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T005.g48,[8,6,0,1,7,2,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T006.g61,[8,6,0,1,7,2,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T006.g61,[8,6,1,0,7,2,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T004.g41,[8,6,5,0,7,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T004.g41,[8,6,0,5,7,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T006.g57,[8,6,0,4,7,2,3,5,1,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,true,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [19,19,16,11,10,10,8,0,0,0,0] [2,2,4,0,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N012

namespace EFLM36Bulk.D010N013
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T005.g47,[8,0,6,5,7,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T004.g42,[8,0,6,5,7,3,1,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T004.g43,[8,0,6,5,7,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T005.g47,[8,0,5,6,7,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T004.g43,[8,0,5,6,7,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T007.g68,[8,5,1,2,7,3,0,4,6,9,10,11,12]⟩,⟨EFLM36Tree.T007.g63,[8,1,5,6,7,3,0,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T011.g94,[8,5,1,0,7,4,3,2,6,9,10,11,12]⟩,⟨EFLM36Tree.T004.g42,[8,0,5,6,7,1,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T007.g63,[8,1,6,5,7,3,0,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T011.g94,[8,5,0,1,7,4,3,2,6,9,10,11,12]⟩,⟨EFLM36Tree.T007.g64,[8,1,5,6,7,2,3,4,0,9,10,11,12]⟩,⟨EFLM36Tree.T005.g46,[8,0,5,6,7,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T004.g41,[8,0,5,6,7,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T006.g56,[8,0,6,4,7,3,1,5,2,9,10,11,12]⟩,⟨EFLM36Tree.T006.g58,[8,0,6,4,7,2,3,5,1,9,10,11,12]⟩,⟨EFLM36Tree.T004.g41,[8,0,6,5,7,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T006.g57,[8,0,6,4,7,2,3,5,1,9,10,11,12]⟩,⟨EFLM36Tree.T006.g56,[8,0,4,6,7,3,1,5,2,9,10,11,12]⟩,⟨EFLM36Tree.T006.g58,[8,0,4,6,7,2,3,5,1,9,10,11,12]⟩,⟨EFLM36Tree.T006.g57,[8,0,4,6,7,2,3,5,1,9,10,11,12]⟩,⟨EFLM36Tree.T013.g117,[8,0,3,6,7,4,2,5,1,9,10,11,12]⟩,⟨EFLM36Tree.T013.g117,[8,0,3,6,7,2,5,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T010.g90,[8,0,4,5,7,3,1,2,6,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,19,17,10,10,10,8,0,0,0,0] [2,2,3,1,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N013

namespace EFLM36Bulk.D010N015
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T011.g95,[8,7,5,6,0,3,4,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T011.g95,[8,7,5,0,6,3,4,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T011.g95,[8,7,0,5,6,3,4,1,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false,false]] 11 [18,18,18,11,10,9,9,0,0,0,0] [3,3,3,0,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N015

namespace EFLM36Bulk.D010N016
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T011.g96,[8,7,5,6,0,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T011.g96,[8,7,5,0,6,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T011.g96,[8,7,0,5,6,2,3,4,1,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false]] 11 [18,18,18,11,11,9,8,0,0,0,0] [3,3,3,0,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N016

namespace EFLM36Bulk.D010N017
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T008.g73,[8,7,0,6,5,1,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T008.g74,[8,7,0,6,5,3,2,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T008.g75,[8,7,0,6,5,4,2,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T008.g76,[8,7,0,6,5,4,3,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T005.g50,[8,5,0,7,6,3,4,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T005.g49,[8,7,0,5,6,2,4,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T005.g50,[8,5,0,6,7,3,4,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T007.g65,[8,7,1,5,6,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T007.g67,[8,7,1,5,6,3,4,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T007.g67,[8,7,1,6,5,3,4,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T007.g66,[8,7,1,5,6,2,3,0,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false]] 11 [19,18,18,10,10,9,9,0,0,0,0] [2,3,3,1,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N017

namespace EFLM36Bulk.D010N018
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T008.g72,[8,5,6,0,7,2,3,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T011.g98,[8,0,6,1,7,4,3,5,2,9,10,11,12]⟩,⟨EFLM36Tree.T008.g75,[8,5,6,0,7,2,4,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T009.g81,[8,5,6,0,7,2,3,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T008.g74,[8,5,6,0,7,2,3,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T005.g49,[8,5,0,7,6,2,4,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T005.g49,[8,5,0,6,7,2,4,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T007.g69,[8,7,1,5,6,3,4,0,2,9,10,11,12]⟩,⟨EFLM36Tree.T009.g80,[8,7,1,6,5,3,4,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T009.g79,[8,7,1,6,5,3,2,4,0,9,10,11,12]⟩,⟨EFLM36Tree.T009.g80,[8,7,1,5,6,3,4,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T009.g79,[8,7,1,5,6,3,2,4,0,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false]] 11 [19,18,18,11,10,9,8,0,0,0,0] [2,3,3,0,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N018

namespace EFLM36Bulk.D010N019
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T008.g73,[8,5,6,0,7,1,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T005.g50,[8,6,0,5,7,3,4,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T011.g97,[8,7,4,6,0,2,3,1,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [19,18,18,11,11,8,8,0,0,0,0] [2,3,3,0,0,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N019

namespace EFLM36Bulk.D010N020
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false]] 11 [19,19,18,10,10,9,8,0,0,0,0] [2,2,3,1,1,1,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false,false],[false,false,true,false,false,true,false,false,false,false],[false,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D010N021.done,EFLM36Bulk.D010N022.done,EFLM36Bulk.D010N023.done,EFLM36Bulk.D010N024.done,EFLM36Bulk.D010N025.done,EFLM36Bulk.D010N026.done,EFLM36Bulk.D010N027.done,EFLM36Bulk.D010N028.done,EFLM36Bulk.D010N029.done,EFLM36Bulk.D010N030.done,EFLM36Bulk.D010N031.done,True.intro⟩
end EFLM36Bulk.D010N020

namespace EFLM36Bulk.D010N032
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T008.g75,[8,0,7,6,5,4,2,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T008.g76,[8,0,7,6,5,4,3,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T008.g74,[8,6,5,0,7,3,2,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T008.g75,[8,0,6,7,5,4,2,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T008.g74,[8,6,0,5,7,3,2,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T014.g121,[8,1,7,6,0,4,5,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T014.g121,[8,1,6,7,0,4,5,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T014.g122,[8,1,6,7,2,4,5,0,3,9,10,11,12]⟩,⟨EFLM36Tree.T008.g71,[8,6,1,2,7,3,4,5,0,9,10,11,12]⟩,⟨EFLM36Tree.T009.g82,[8,6,1,0,7,3,4,5,2,9,10,11,12]⟩,⟨EFLM36Tree.T008.g76,[8,0,6,7,5,4,3,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T009.g82,[8,6,0,1,7,3,4,5,2,9,10,11,12]⟩,⟨EFLM36Tree.T011.g95,[8,0,5,6,7,4,3,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T007.g67,[8,6,5,1,7,3,4,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T009.g79,[8,5,6,1,7,2,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T007.g66,[8,5,6,1,7,2,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T007.g67,[8,6,1,5,7,3,4,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T009.g79,[8,5,1,6,7,2,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T007.g66,[8,5,1,6,7,2,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g78,[8,6,0,4,7,3,2,1,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [19,19,18,11,10,8,8,0,0,0,0] [2,2,3,0,1,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N032

namespace EFLM36Bulk.D010N033
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,19,19,10,10,8,8,0,0,0,0] [2,2,2,1,1,2,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false,false],[false,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D010N034.done,EFLM36Bulk.D010N035.done,EFLM36Bulk.D010N036.done,EFLM36Bulk.D010N037.done,EFLM36Bulk.D010N038.done,EFLM36Bulk.D010N039.done,True.intro⟩
end EFLM36Bulk.D010N033

namespace EFLM36Bulk.D011N003
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T001.g18,[7,6,1,4,5,0,2,3,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false]] 11 [19,18,18,18,11,9,0,0,0,0,0] [2,3,3,3,0,1,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D011N003
