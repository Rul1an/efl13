module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B290
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R249 : EFLQuadHall.rootGood [9,7,4,3,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R249N000
def R250N000plans : List Cert := [
]
theorem R250N000 : EFLQuadHall.Node [] 13 [9,7,5,2,1,0,0,0,0,0,0,0,0] [9,7,5,2,1,0,0,0,0,0,0,0,0] [9,7,5,2,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R250N000plans <;> decide +kernel
theorem R250 : EFLQuadHall.rootGood [9,7,5,2,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R250N000
def R251N000plans : List Cert := [
]
theorem R251N000 : EFLQuadHall.Node [] 13 [9,7,5,3,0,0,0,0,0,0,0,0,0] [9,7,5,3,0,0,0,0,0,0,0,0,0] [9,7,5,3,0,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R251N000plans <;> decide +kernel
theorem R251 : EFLQuadHall.rootGood [9,7,5,3,0,0,0,0,0,0,0,0,0] := EFLQuadHall.root R251N000
def R252N000plans : List Cert := [
]
theorem R252N000 : EFLQuadHall.Node [] 13 [9,7,6,1,1,0,0,0,0,0,0,0,0] [9,7,6,1,1,0,0,0,0,0,0,0,0] [9,7,6,1,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R252N000plans <;> decide +kernel
theorem R252 : EFLQuadHall.rootGood [9,7,6,1,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R252N000
def R253N000plans : List Cert := [
]
theorem R253N000 : EFLQuadHall.Node [] 13 [9,7,7,1,0,0,0,0,0,0,0,0,0] [9,7,7,1,0,0,0,0,0,0,0,0,0] [9,7,7,1,0,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R253N000plans <;> decide +kernel
end EFLQuadHallTree
