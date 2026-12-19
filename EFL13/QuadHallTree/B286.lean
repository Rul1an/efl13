module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B285
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R229 : EFLQuadHall.rootGood [9,5,4,3,2,1,0,0,0,0,0,0,0] := EFLQuadHall.root R229N000
def R230N000plans : List Cert := [
]
theorem R230N000 : EFLQuadHall.Node [] 13 [9,5,4,3,3,0,0,0,0,0,0,0,0] [9,5,4,3,3,0,0,0,0,0,0,0,0] [9,5,4,3,3,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R230N000plans <;> decide +kernel
theorem R230 : EFLQuadHall.rootGood [9,5,4,3,3,0,0,0,0,0,0,0,0] := EFLQuadHall.root R230N000
def R231N000plans : List Cert := [
]
theorem R231N000 : EFLQuadHall.Node [] 13 [9,5,4,4,1,1,0,0,0,0,0,0,0] [9,5,4,4,1,1,0,0,0,0,0,0,0] [9,5,4,4,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R231N000plans <;> decide +kernel
theorem R231 : EFLQuadHall.rootGood [9,5,4,4,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R231N000
def R232N000plans : List Cert := [
]
theorem R232N000 : EFLQuadHall.Node [] 13 [9,5,5,2,2,1,0,0,0,0,0,0,0] [9,5,5,2,2,1,0,0,0,0,0,0,0] [9,5,5,2,2,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R232N000plans <;> decide +kernel
theorem R232 : EFLQuadHall.rootGood [9,5,5,2,2,1,0,0,0,0,0,0,0] := EFLQuadHall.root R232N000
def R233N000plans : List Cert := [
]
theorem R233N000 : EFLQuadHall.Node [] 13 [9,5,5,3,2,0,0,0,0,0,0,0,0] [9,5,5,3,2,0,0,0,0,0,0,0,0] [9,5,5,3,2,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R233N000plans <;> decide +kernel
end EFLQuadHallTree
