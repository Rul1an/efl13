module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B179
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R017N006plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 6),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(2, 7),(5, 6)],[],[(2, 7),(2, 3),(0, 3),(0, 4),(0, 1),(0, 6),(1, 3),(1, 4),(1, 5),(2, 4),(2, 5),(5, 6)]⟩]
theorem R017N006 : EFLQuadHall.Node [[true,false,true,true,false,true,false,false,false,false,false,false]] 12 [9,8,7,7,6,5,2,0,0,0,0,0] [3,4,2,2,3,1,1,0,0,0,0,0] [4,4,3,3,3,2,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R017N006plans <;> decide +kernel
def R017N007plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 7),(2, 3),(2, 4),(2, 5),(2, 6),(5, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(1, 4),(2, 3),(2, 4),(2, 5),(2, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 6),(2, 3),(2, 4),(2, 5),(2, 7),(5, 6)],[],[(2, 7),(2, 3),(0, 3),(0, 4),(0, 1),(0, 5),(1, 3),(1, 4),(1, 6),(2, 4),(2, 5),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 6),(2, 7),(5, 6)],[],[(2, 7),(2, 3),(0, 3),(0, 4),(0, 1),(0, 5),(1, 3),(1, 4),(1, 5),(2, 4),(2, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(2, 6),(6, 7)],[],[(6, 7),(2, 6),(2, 3),(0, 3),(0, 4),(0, 1),(0, 5),(1, 3),(1, 4),(1, 5),(2, 4),(2, 5)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 7),(2, 3),(2, 4),(2, 5),(4, 6),(5, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(1, 2),(2, 3),(2, 4),(2, 5),(4, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(2, 7),(4, 6),(5, 6)],[],[(2, 7),(2, 3),(0, 3),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 4),(2, 5),(4, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(2, 5),(5, 6),(6, 7)],[],[(5, 6),(0, 5),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 4),(2, 3),(2, 4),(2, 5),(6, 7)]⟩]
theorem R017N007 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false]] 12 [9,8,7,7,7,4,2,0,0,0,0,0] [3,4,2,2,2,2,1,0,0,0,0,0] [4,4,3,3,3,2,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R017N007plans <;> decide +kernel
def R017N008plans : List Cert := [
]
theorem R017N008 : EFLQuadHall.Node [[true,true,false,false,false,true,true,false,false,false,false,false]] 12 [9,9,6,6,6,5,3,0,0,0,0,0] [3,3,3,3,3,1,0,0,0,0,0,0] [4,4,3,3,3,2,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R017N008plans <;> decide +kernel
def R017N009plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(4, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(4, 6),(5, 6)]⟩]
theorem R017N009 : EFLQuadHall.Node [[true,true,true,false,false,false,true,false,false,false,false,false]] 12 [9,9,7,6,6,4,3,0,0,0,0,0] [3,3,2,3,3,2,0,0,0,0,0,0] [4,4,3,3,3,2,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R017N009plans <;> decide +kernel
def R017N010plans : List Cert := [
]
theorem R017N010 : EFLQuadHall.Node [[true,true,true,false,false,true,false,false,false,false,false,false]] 12 [9,9,7,6,6,5,2,0,0,0,0,0] [3,3,2,3,3,1,1,0,0,0,0,0] [4,4,3,3,3,2,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R017N010plans <;> decide +kernel
def R017N011plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 3),(2, 4),(2, 5),(4, 6),(5, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 3),(2, 4),(2, 5),(4, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 4),(1, 5),(2, 3),(2, 5),(2, 7),(4, 6),(5, 6)],[],[(2, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 3),(1, 4),(1, 5),(2, 5),(4, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(5, 6),(6, 7)],[],[(5, 6),(1, 5),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 4),(2, 3),(2, 4),(2, 5),(6, 7)]⟩]
theorem R017N011 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false]] 12 [9,9,7,7,6,4,2,0,0,0,0,0] [3,3,2,2,3,2,1,0,0,0,0,0] [4,4,3,3,3,2,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R017N011plans <;> decide +kernel
theorem R017N000 : EFLQuadHall.Node [] 13 [4,4,4,3,3,3,2,1,0,0,0,0,0] [4,4,4,3,3,3,2,1,0,0,0,0,0] [4,4,4,3,3,3,2,1,0,0,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,true,true,false,true,true,false,false,false,false,false],[false,false,true,true,true,false,true,false,false,false,false,false],[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,true,false,false,false,false,false],[true,false,true,true,false,false,true,false,false,false,false,false],[true,false,true,true,false,true,false,false,false,false,false,false],[true,false,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,true,true,false,false,false,false,false],[true,true,true,false,false,false,true,false,false,false,false,false],[true,true,true,false,false,true,false,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R017N001,R017N002,R017N003,R017N004,R017N005,R017N006,R017N007,R017N008,R017N009,R017N010,R017N011,True.intro⟩
theorem R017 : EFLQuadHall.rootGood [4,4,4,3,3,3,2,1,0,0,0,0,0] := EFLQuadHall.root R017N000
end EFLQuadHallTree
