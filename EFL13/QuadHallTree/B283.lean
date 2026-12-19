module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B282
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R217 : EFLQuadHall.rootGood [9,4,2,2,2,2,1,1,1,0,0,0,0] := EFLQuadHall.root R217N000
def R218N000plans : List Cert := [
]
theorem R218N000 : EFLQuadHall.Node [] 13 [9,4,3,2,2,2,1,1,0,0,0,0,0] [9,4,3,2,2,2,1,1,0,0,0,0,0] [9,4,3,2,2,2,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R218N000plans <;> decide +kernel
theorem R218 : EFLQuadHall.rootGood [9,4,3,2,2,2,1,1,0,0,0,0,0] := EFLQuadHall.root R218N000
def R219N000plans : List Cert := [
]
theorem R219N000 : EFLQuadHall.Node [] 13 [9,4,3,3,2,2,1,0,0,0,0,0,0] [9,4,3,3,2,2,1,0,0,0,0,0,0] [9,4,3,3,2,2,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R219N000plans <;> decide +kernel
theorem R219 : EFLQuadHall.rootGood [9,4,3,3,2,2,1,0,0,0,0,0,0] := EFLQuadHall.root R219N000
def R220N000plans : List Cert := [
]
theorem R220N000 : EFLQuadHall.Node [] 13 [9,4,3,3,3,2,0,0,0,0,0,0,0] [9,4,3,3,3,2,0,0,0,0,0,0,0] [9,4,3,3,3,2,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R220N000plans <;> decide +kernel
theorem R220 : EFLQuadHall.rootGood [9,4,3,3,3,2,0,0,0,0,0,0,0] := EFLQuadHall.root R220N000
def R221N000plans : List Cert := [
]
theorem R221N000 : EFLQuadHall.Node [] 13 [9,4,4,2,2,1,1,1,0,0,0,0,0] [9,4,4,2,2,1,1,1,0,0,0,0,0] [9,4,4,2,2,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R221N000plans <;> decide +kernel
end EFLQuadHallTree
