module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B269
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R165 : EFLQuadHall.rootGood [8,3,3,3,2,2,2,1,0,0,0,0,0] := EFLQuadHall.root R165N000
def R166N000plans : List Cert := [
]
theorem R166N000 : EFLQuadHall.Node [] 13 [8,3,3,3,3,2,2,0,0,0,0,0,0] [8,3,3,3,3,2,2,0,0,0,0,0,0] [8,3,3,3,3,2,2,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R166N000plans <;> decide +kernel
theorem R166 : EFLQuadHall.rootGood [8,3,3,3,3,2,2,0,0,0,0,0,0] := EFLQuadHall.root R166N000
def R167N000plans : List Cert := [
.hall ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(0, 8),(0, 9),(1, 2),(1, 3),(1, 4),(1, 5)],[(6, 7),(8, 9)],(0, 2),[0,1]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 6),(0, 7),(0, 8),(0, 9),(1, 2),(1, 3),(1, 5),(4, 5)],[(6, 7),(8, 9)],(0, 1),[0,1,4]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(0, 8),(1, 2),(1, 3),(1, 9),(4, 5)],[(6, 7),(8, 9)],(0, 1),[0,1,4]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(5, 9)],[(6, 7),(8, 9)],(0, 1),[1,0,5]⟩]
theorem R167N000 : EFLQuadHall.Node [] 13 [8,4,2,2,2,2,1,1,1,1,0,0,0] [8,4,2,2,2,2,1,1,1,1,0,0,0] [8,4,2,2,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R167N000plans <;> decide +kernel
theorem R167 : EFLQuadHall.rootGood [8,4,2,2,2,2,1,1,1,1,0,0,0] := EFLQuadHall.root R167N000
def R168N000plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 5)],[(0, 5)],[(2, 5),(1, 2),(0, 2),(0, 6),(0, 7),(0, 1),(0, 3),(0, 4),(0, 8),(1, 3),(1, 4)]⟩]
theorem R168N000 : EFLQuadHall.Node [] 13 [8,4,3,2,2,2,1,1,1,0,0,0,0] [8,4,3,2,2,2,1,1,1,0,0,0,0] [8,4,3,2,2,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R168N000plans <;> decide +kernel
theorem R168 : EFLQuadHall.rootGood [8,4,3,2,2,2,1,1,1,0,0,0,0] := EFLQuadHall.root R168N000
def R169N000plans : List Cert := [
]
theorem R169N000 : EFLQuadHall.Node [] 13 [8,4,3,3,2,2,1,1,0,0,0,0,0] [8,4,3,3,2,2,1,1,0,0,0,0,0] [8,4,3,3,2,2,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R169N000plans <;> decide +kernel
end EFLQuadHallTree
