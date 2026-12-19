module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R135N000plans : List Cert := [
]
theorem R135N000 : EFLQuadHall.Node [] 13 [7,6,3,3,3,2,0,0,0,0,0,0,0] [7,6,3,3,3,2,0,0,0,0,0,0,0] [7,6,3,3,3,2,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R135N000plans <;> decide +kernel
theorem R135 : EFLQuadHall.rootGood [7,6,3,3,3,2,0,0,0,0,0,0,0] := EFLQuadHall.root R135N000
def R136N000plans : List Cert := [
]
theorem R136N000 : EFLQuadHall.Node [] 13 [7,6,4,2,2,1,1,1,0,0,0,0,0] [7,6,4,2,2,1,1,1,0,0,0,0,0] [7,6,4,2,2,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R136N000plans <;> decide +kernel
theorem R136 : EFLQuadHall.rootGood [7,6,4,2,2,1,1,1,0,0,0,0,0] := EFLQuadHall.root R136N000
def R137N000plans : List Cert := [
]
theorem R137N000 : EFLQuadHall.Node [] 13 [7,6,4,3,2,1,1,0,0,0,0,0,0] [7,6,4,3,2,1,1,0,0,0,0,0,0] [7,6,4,3,2,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R137N000plans <;> decide +kernel
theorem R137 : EFLQuadHall.rootGood [7,6,4,3,2,1,1,0,0,0,0,0,0] := EFLQuadHall.root R137N000
def R138N000plans : List Cert := [
]
theorem R138N000 : EFLQuadHall.Node [] 13 [7,6,4,3,3,1,0,0,0,0,0,0,0] [7,6,4,3,3,1,0,0,0,0,0,0,0] [7,6,4,3,3,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R138N000plans <;> decide +kernel
theorem R138 : EFLQuadHall.rootGood [7,6,4,3,3,1,0,0,0,0,0,0,0] := EFLQuadHall.root R138N000
end EFLQuadHallTree
