module
public import EFL13.M36Bulk.H09B031
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T007
public import EFL13.M36Tree.T008
public import EFL13.M36Tree.T009
public import EFL13.M36Tree.T011
public import EFL13.M36Tree.T014
public import EFL13.M36Tree.T029
public import EFL13.M36Tree.T030
public import EFL13.M36Tree.T031
public import EFL13.M36Tree.T034
public import EFL13.M36Tree.T038
public import EFL13.M36Tree.T045
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T047
@[expose] public section

namespace EFLM36Bulk.D009N051
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T030.g247,[9,1,7,8,3,4,5,6,0,2,10,11,12]⟩,⟨EFLM36Tree.T029.g245,[9,1,7,8,3,4,2,6,0,5,10,11,12]⟩,⟨EFLM36Tree.T031.g260,[9,0,7,8,3,4,2,5,1,6,10,11,12]⟩,⟨EFLM36Tree.T034.g283,[9,1,7,8,2,3,4,6,5,0,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [38,21,21,20,18,16,16,0,0,0] [2,0,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N051

namespace EFLM36Bulk.D009N052
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false]] 10 [39,20,20,20,18,17,16,0,0,0] [1,1,1,1,1,1,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false,false],[false,false,false,false,true,false,false,false,false],[false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D009N053.done,EFLM36Bulk.D009N054.done,EFLM36Bulk.D009N055.done,EFLM36Bulk.D009N056.done,True.intro⟩
end EFLM36Bulk.D009N052

namespace EFLM36Bulk.D009N057
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T045.g368,[9,0,4,8,2,3,5,6,1,7,10,11,12]⟩,⟨EFLM36Tree.T045.g368,[9,0,4,8,2,5,3,6,1,7,10,11,12]⟩,⟨EFLM36Tree.T045.g367,[9,0,4,8,3,1,5,6,2,7,10,11,12]⟩,⟨EFLM36Tree.T045.g368,[9,0,4,8,5,2,3,6,1,7,10,11,12]⟩,⟨EFLM36Tree.T045.g367,[9,0,4,8,1,5,3,6,2,7,10,11,12]⟩,⟨EFLM36Tree.T045.g370,[9,0,4,8,3,2,5,6,7,1,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [39,20,20,20,19,16,16,0,0,0] [1,1,1,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N057

namespace EFLM36Bulk.D009N058
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T038.g318,[9,8,5,0,1,3,4,2,6,7,10,11,12]⟩,⟨EFLM36Tree.T046.g377,[9,6,0,8,4,3,5,2,1,7,10,11,12]⟩,⟨EFLM36Tree.T046.g377,[9,8,0,6,4,3,5,1,2,7,10,11,12]⟩,⟨EFLM36Tree.T046.g377,[9,6,0,8,4,5,3,2,1,7,10,11,12]⟩,⟨EFLM36Tree.T046.g377,[9,8,0,6,4,5,3,1,2,7,10,11,12]⟩,⟨EFLM36Tree.T046.g376,[9,6,0,8,4,1,5,2,3,7,10,11,12]⟩,⟨EFLM36Tree.T045.g370,[9,0,8,4,3,2,5,6,7,1,10,11,12]⟩,⟨EFLM36Tree.T047.g383,[9,8,6,0,2,4,5,3,1,7,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [39,21,20,20,18,16,16,0,0,0] [1,0,1,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N058

namespace EFLM36Bulk.D010N021
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T008.g73,[8,0,7,6,5,1,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T008.g74,[8,0,7,6,5,3,2,4,1,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [38,36,20,20,19,17,0,0,0,0] [2,3,1,1,0,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N021

namespace EFLM36Bulk.D010N022
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T011.g98,[8,6,0,1,7,4,3,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T008.g72,[8,6,5,0,7,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T008.g75,[8,6,5,0,7,2,4,3,1,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,false,true,false,false,true,false,false,false,false]] 10 [38,36,21,20,18,17,0,0,0,0] [2,3,0,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N022

namespace EFLM36Bulk.D010N023
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T009.g81,[8,6,5,0,7,2,3,1,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false]] 10 [38,36,21,20,19,16,0,0,0,0] [2,3,0,1,0,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N023

namespace EFLM36Bulk.D010N024
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T008.g73,[8,6,5,0,7,1,2,3,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [38,36,21,21,18,16,0,0,0,0] [2,3,0,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N024

namespace EFLM36Bulk.D010N025
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T008.g73,[8,0,6,7,5,1,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T011.g98,[8,6,1,0,7,4,3,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T009.g81,[8,6,0,5,7,2,3,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T008.g73,[8,6,0,5,7,1,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T008.g70,[8,6,1,2,7,0,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T008.g71,[8,7,1,2,6,3,4,0,5,9,10,11,12]⟩,⟨EFLM36Tree.T014.g120,[8,0,7,6,1,2,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T014.g121,[8,0,7,6,1,4,5,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T014.g121,[8,7,0,1,6,4,5,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T008.g71,[8,1,7,6,2,3,4,5,0,9,10,11,12]⟩,⟨EFLM36Tree.T009.g82,[8,1,7,6,0,3,4,5,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false]] 10 [38,37,20,20,18,17,0,0,0,0] [2,2,1,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N025

namespace EFLM36Bulk.D010N026
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T008.g72,[8,6,0,5,7,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T014.g120,[8,0,6,7,1,2,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T014.g121,[8,0,6,7,1,4,5,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T014.g121,[8,6,0,1,7,4,5,3,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false]] 10 [38,37,20,20,19,16,0,0,0,0] [2,2,1,1,0,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N026

namespace EFLM36Bulk.D010N027
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T008.g74,[8,0,6,7,5,3,2,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T008.g75,[8,6,0,5,7,4,2,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T014.g121,[8,7,1,0,6,4,5,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T008.g71,[8,1,6,7,2,3,4,5,0,9,10,11,12]⟩,⟨EFLM36Tree.T009.g82,[8,1,6,7,0,3,4,5,2,9,10,11,12]⟩,⟨EFLM36Tree.T014.g121,[8,6,1,0,7,4,5,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T014.g122,[8,6,1,2,7,4,5,0,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [38,37,21,20,18,16,0,0,0,0] [2,2,0,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N027

namespace EFLM36Bulk.D010N028
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T011.g96,[8,0,5,6,7,2,3,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T011.g96,[8,5,0,6,7,2,3,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T011.g95,[8,5,6,0,7,4,3,1,2,9,10,11,12]⟩,⟨EFLM36Tree.T007.g65,[8,5,6,1,7,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T009.g80,[8,6,5,1,7,3,4,0,2,9,10,11,12]⟩,⟨EFLM36Tree.T009.g80,[8,5,6,1,7,3,4,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T011.g97,[8,6,0,4,7,2,3,1,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false]] 10 [39,36,20,20,18,17,0,0,0,0] [1,3,1,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D010N028
