module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R039N000plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(1, 5),(1, 7),(6, 8),(7, 9)],[],[(6, 8),(0, 6),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 5),(1, 7),(7, 9)]⟩,
.hall ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(1, 5),(1, 6),(7, 8),(7, 9)],[(0, 1),(8, 9)],(0, 2),[0,1,7]⟩]
theorem R039N000 : EFLQuadHall.Node [] 13 [5,5,2,2,2,2,2,2,1,1,0,0,0] [5,5,2,2,2,2,2,2,1,1,0,0,0] [5,5,2,2,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R039N000plans <;> decide +kernel
theorem R039 : EFLQuadHall.rootGood [5,5,2,2,2,2,2,2,1,1,0,0,0] := EFLQuadHall.root R039N000
def R040N000plans : List Cert := [
]
theorem R040N000 : EFLQuadHall.Node [] 13 [5,5,3,2,2,2,2,2,1,0,0,0,0] [5,5,3,2,2,2,2,2,1,0,0,0,0] [5,5,3,2,2,2,2,2,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R040N000plans <;> decide +kernel
theorem R040 : EFLQuadHall.rootGood [5,5,3,2,2,2,2,2,1,0,0,0,0] := EFLQuadHall.root R040N000
def R041N000plans : List Cert := [
]
theorem R041N000 : EFLQuadHall.Node [] 13 [5,5,3,3,2,2,2,2,0,0,0,0,0] [5,5,3,3,2,2,2,2,0,0,0,0,0] [5,5,3,3,2,2,2,2,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R041N000plans <;> decide +kernel
theorem R041 : EFLQuadHall.rootGood [5,5,3,3,2,2,2,2,0,0,0,0,0] := EFLQuadHall.root R041N000
def R042N000plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(1, 5),(1, 6),(2, 7),(2, 8)],[],[(2, 7),(2, 8),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(1, 5),(1, 6)]⟩]
theorem R042N000 : EFLQuadHall.Node [] 13 [5,5,4,2,2,2,2,1,1,0,0,0,0] [5,5,4,2,2,2,2,1,1,0,0,0,0] [5,5,4,2,2,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R042N000plans <;> decide +kernel
theorem R042 : EFLQuadHall.rootGood [5,5,4,2,2,2,2,1,1,0,0,0,0] := EFLQuadHall.root R042N000
end EFLQuadHallTree
