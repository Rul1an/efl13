module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B313
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R341 : EFLQuadHall.rootGood [12,5,3,2,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R341N000
def R342N000plans : List Cert := [
]
theorem R342N000 : EFLQuadHall.Node [] 13 [12,5,3,3,1,0,0,0,0,0,0,0,0] [12,5,3,3,1,0,0,0,0,0,0,0,0] [12,5,3,3,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R342N000plans <;> decide +kernel
theorem R342 : EFLQuadHall.rootGood [12,5,3,3,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R342N000
def R343N000plans : List Cert := [
]
theorem R343N000 : EFLQuadHall.Node [] 13 [12,5,4,1,1,1,0,0,0,0,0,0,0] [12,5,4,1,1,1,0,0,0,0,0,0,0] [12,5,4,1,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R343N000plans <;> decide +kernel
theorem R343 : EFLQuadHall.rootGood [12,5,4,1,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R343N000
def R344N000plans : List Cert := [
]
theorem R344N000 : EFLQuadHall.Node [] 13 [12,5,5,1,1,0,0,0,0,0,0,0,0] [12,5,5,1,1,0,0,0,0,0,0,0,0] [12,5,5,1,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R344N000plans <;> decide +kernel
theorem R344 : EFLQuadHall.rootGood [12,5,5,1,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R344N000
def R345N000plans : List Cert := [
]
theorem R345N000 : EFLQuadHall.Node [] 13 [12,6,2,1,1,1,1,0,0,0,0,0,0] [12,6,2,1,1,1,1,0,0,0,0,0,0] [12,6,2,1,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R345N000plans <;> decide +kernel
end EFLQuadHallTree
