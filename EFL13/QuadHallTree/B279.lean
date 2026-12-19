module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B278
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R201 : EFLQuadHall.rootGood [8,7,3,3,3,0,0,0,0,0,0,0,0] := EFLQuadHall.root R201N000
def R202N000plans : List Cert := [
]
theorem R202N000 : EFLQuadHall.Node [] 13 [8,7,4,2,1,1,1,0,0,0,0,0,0] [8,7,4,2,1,1,1,0,0,0,0,0,0] [8,7,4,2,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R202N000plans <;> decide +kernel
theorem R202 : EFLQuadHall.rootGood [8,7,4,2,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R202N000
def R203N000plans : List Cert := [
]
theorem R203N000 : EFLQuadHall.Node [] 13 [8,7,4,3,1,1,0,0,0,0,0,0,0] [8,7,4,3,1,1,0,0,0,0,0,0,0] [8,7,4,3,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R203N000plans <;> decide +kernel
theorem R203 : EFLQuadHall.rootGood [8,7,4,3,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R203N000
def R204N000plans : List Cert := [
]
theorem R204N000 : EFLQuadHall.Node [] 13 [8,7,5,2,1,1,0,0,0,0,0,0,0] [8,7,5,2,1,1,0,0,0,0,0,0,0] [8,7,5,2,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R204N000plans <;> decide +kernel
theorem R204 : EFLQuadHall.rootGood [8,7,5,2,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R204N000
def R205N000plans : List Cert := [
]
theorem R205N000 : EFLQuadHall.Node [] 13 [8,7,5,3,1,0,0,0,0,0,0,0,0] [8,7,5,3,1,0,0,0,0,0,0,0,0] [8,7,5,3,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R205N000plans <;> decide +kernel
end EFLQuadHallTree
