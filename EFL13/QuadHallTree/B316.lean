module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B315
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R349 : EFLQuadHall.rootGood [12,8,1,1,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R349N000
def R350N000plans : List Cert := [
]
theorem R350N000 : EFLQuadHall.Node [] 13 [12,9,1,1,1,0,0,0,0,0,0,0,0] [12,9,1,1,1,0,0,0,0,0,0,0,0] [12,9,1,1,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R350N000plans <;> decide +kernel
theorem R350 : EFLQuadHall.rootGood [12,9,1,1,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R350N000
end EFLQuadHallTree
