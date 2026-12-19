module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B271
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R173 : EFLQuadHall.rootGood [8,4,4,3,2,1,1,1,0,0,0,0,0] := EFLQuadHall.root R173N000
def R174N000plans : List Cert := [
]
theorem R174N000 : EFLQuadHall.Node [] 13 [8,4,4,3,3,1,1,0,0,0,0,0,0] [8,4,4,3,3,1,1,0,0,0,0,0,0] [8,4,4,3,3,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R174N000plans <;> decide +kernel
theorem R174 : EFLQuadHall.rootGood [8,4,4,3,3,1,1,0,0,0,0,0,0] := EFLQuadHall.root R174N000
def R175N000plans : List Cert := [
]
theorem R175N000 : EFLQuadHall.Node [] 13 [8,4,4,4,1,1,1,1,0,0,0,0,0] [8,4,4,4,1,1,1,1,0,0,0,0,0] [8,4,4,4,1,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R175N000plans <;> decide +kernel
theorem R175 : EFLQuadHall.rootGood [8,4,4,4,1,1,1,1,0,0,0,0,0] := EFLQuadHall.root R175N000
def R176N000plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(1, 5)],[(0, 5)],[(1, 5),(1, 2),(1, 3),(0, 1),(0, 6),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 4)]⟩]
theorem R176N000 : EFLQuadHall.Node [] 13 [8,5,2,2,2,2,1,1,1,0,0,0,0] [8,5,2,2,2,2,1,1,1,0,0,0,0] [8,5,2,2,2,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R176N000plans <;> decide +kernel
theorem R176 : EFLQuadHall.rootGood [8,5,2,2,2,2,1,1,1,0,0,0,0] := EFLQuadHall.root R176N000
def R177N000plans : List Cert := [
]
theorem R177N000 : EFLQuadHall.Node [] 13 [8,5,3,2,2,2,1,1,0,0,0,0,0] [8,5,3,2,2,2,1,1,0,0,0,0,0] [8,5,3,2,2,2,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R177N000plans <;> decide +kernel
end EFLQuadHallTree
