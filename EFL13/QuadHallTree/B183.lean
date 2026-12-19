module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B182
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R019N016plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 2),(1, 3),(1, 8),(2, 4),(2, 5),(3, 4),(3, 5),(3, 9)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 4),(2, 5),(3, 4),(3, 5),(3, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 2),(1, 3),(1, 8),(2, 3),(2, 9),(3, 4),(3, 5),(4, 5)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 3),(2, 9),(3, 4),(3, 5),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 2),(1, 3),(1, 8),(2, 3),(2, 4),(3, 5),(3, 9),(4, 5)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 3),(2, 4),(3, 5),(3, 9),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 2),(1, 3),(1, 8),(2, 3),(2, 4),(3, 4),(3, 5),(5, 9)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 3),(2, 4),(3, 4),(3, 5),(5, 9)]⟩]
theorem R019N016 : EFLQuadHall.Node [[true,true,false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false]] 11 [19,17,8,8,6,6,5,4,0,0,0] [2,3,2,2,0,0,0,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N016plans <;> decide +kernel
def R019N017plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 2),(1, 3),(1, 4),(2, 5),(2, 8),(3, 4),(3, 5),(3, 9)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 5),(2, 8),(3, 4),(3, 5),(3, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 2),(1, 3),(1, 4),(2, 4),(2, 5),(3, 5),(3, 8),(3, 9)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 4),(2, 5),(3, 5),(3, 8),(3, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 8),(3, 5),(3, 9),(4, 5)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 8),(3, 5),(3, 9),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 8),(3, 4),(3, 5),(5, 9)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 8),(3, 4),(3, 5),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 8),(3, 9),(4, 5)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 8),(3, 9),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 5),(3, 8),(4, 9)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 5),(3, 8),(4, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 4),(3, 8),(5, 9)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 4),(3, 8),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(3, 5),(3, 8),(5, 9)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(3, 5),(3, 8),(5, 9)]⟩]
theorem R019N017 : EFLQuadHall.Node [[true,true,false,false,false,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,17,9,8,6,6,4,4,0,0,0] [2,3,1,2,0,0,1,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N017plans <;> decide +kernel
theorem R019N007 : EFLQuadHall.Node [[true,true,false,false,false,true,true,false,false,false,false,false]] 12 [9,9,8,4,4,3,3,2,2,0,0,0] [3,3,4,2,2,0,0,1,1,0,0,0] [4,4,4,2,2,1,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,true,false,false,false,true,true,false,false,false],[false,false,true,true,false,false,true,false,false,false,false],[false,true,false,false,false,false,true,true,false,false,false],[false,true,true,false,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false],[true,false,true,false,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R019N008,R019N009,R019N010,R019N011,R019N012,R019N013,R019N014,R019N015,R019N016,R019N017,True.intro⟩
def R019N019plans : List Cert := [
]
theorem R019N019 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false]] 11 [18,16,10,8,6,5,5,5,0,0,0] [3,4,1,2,0,0,0,0,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N019plans <;> decide +kernel
def R019N020plans : List Cert := [
]
theorem R019N020 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false,false]] 11 [18,16,10,9,6,5,5,4,0,0,0] [3,4,1,1,0,0,0,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N020plans <;> decide +kernel
def R019N021plans : List Cert := [
]
theorem R019N021 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false,false]] 11 [18,16,11,8,6,5,5,4,0,0,0] [3,4,0,2,0,0,0,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N021plans <;> decide +kernel
def R019N022plans : List Cert := [
]
theorem R019N022 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false]] 11 [18,16,11,9,6,5,4,4,0,0,0] [3,4,0,1,0,0,1,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N022plans <;> decide +kernel
def R019N023plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 3),(1, 7),(1, 8),(2, 3),(2, 5),(2, 9),(3, 4),(3, 5)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 7),(1, 3),(1, 8),(2, 3),(2, 5),(2, 9),(3, 4),(3, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 3),(1, 7),(1, 8),(2, 3),(2, 4),(2, 5),(3, 5),(3, 9)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 7),(1, 3),(1, 8),(2, 3),(2, 4),(2, 5),(3, 5),(3, 9)]⟩]
theorem R019N023 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false]] 11 [18,17,10,8,6,5,5,4,0,0,0] [3,3,1,2,0,0,0,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N023plans <;> decide +kernel
end EFLQuadHallTree
