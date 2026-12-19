module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R075N000plans : List Cert := [
]
theorem R075N000 : EFLQuadHall.Node [] 13 [6,5,3,3,3,2,2,0,0,0,0,0,0] [6,5,3,3,3,2,2,0,0,0,0,0,0] [6,5,3,3,3,2,2,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R075N000plans <;> decide +kernel
theorem R075 : EFLQuadHall.rootGood [6,5,3,3,3,2,2,0,0,0,0,0,0] := EFLQuadHall.root R075N000
def R076N000plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 6),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(1, 5),(2, 4),(2, 5)],[(2, 5)],[(1, 5),(1, 2),(1, 3),(0, 1),(0, 3),(0, 2),(0, 6),(0, 7),(0, 8),(1, 4),(2, 4)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 6),(0, 7),(1, 2),(1, 3),(1, 4),(1, 5),(2, 5),(2, 8)],[],[(2, 8),(2, 5),(1, 2),(0, 2),(0, 6),(0, 1),(0, 3),(0, 4),(0, 7),(1, 3),(1, 4),(1, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(1, 5),(2, 7),(2, 8)],[],[(2, 7),(2, 8),(1, 2),(0, 2),(0, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 5)]⟩]
theorem R076N000 : EFLQuadHall.Node [] 13 [6,5,4,2,2,2,1,1,1,0,0,0,0] [6,5,4,2,2,2,1,1,1,0,0,0,0] [6,5,4,2,2,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R076N000plans <;> decide +kernel
theorem R076 : EFLQuadHall.rootGood [6,5,4,2,2,2,1,1,1,0,0,0,0] := EFLQuadHall.root R076N000
def R077N000plans : List Cert := [
]
theorem R077N000 : EFLQuadHall.Node [] 13 [6,5,4,3,2,2,1,1,0,0,0,0,0] [6,5,4,3,2,2,1,1,0,0,0,0,0] [6,5,4,3,2,2,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R077N000plans <;> decide +kernel
theorem R077 : EFLQuadHall.rootGood [6,5,4,3,2,2,1,1,0,0,0,0,0] := EFLQuadHall.root R077N000
def R078N000plans : List Cert := [
]
theorem R078N000 : EFLQuadHall.Node [] 13 [6,5,4,3,3,2,1,0,0,0,0,0,0] [6,5,4,3,3,2,1,0,0,0,0,0,0] [6,5,4,3,3,2,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R078N000plans <;> decide +kernel
theorem R078 : EFLQuadHall.rootGood [6,5,4,3,3,2,1,0,0,0,0,0,0] := EFLQuadHall.root R078N000
end EFLQuadHallTree
