module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R011N064plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 8),(0, 9),(1, 2),(1, 5),(1, 6),(2, 5),(2, 7),(3, 4),(3, 6),(3, 7)],[],[(0, 8),(0, 4),(0, 1),(0, 9),(1, 2),(1, 5),(1, 6),(2, 5),(2, 7),(3, 4),(3, 6),(3, 7)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 8),(0, 9),(1, 2),(1, 5),(1, 6),(2, 4),(2, 7),(3, 5),(3, 6),(3, 7)],[],[(0, 8),(0, 4),(0, 1),(0, 9),(1, 2),(1, 5),(1, 6),(2, 4),(2, 7),(3, 5),(3, 6),(3, 7)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(2, 6),(2, 7),(3, 5),(3, 6),(3, 7)],[],[(0, 8),(0, 4),(0, 1),(0, 9),(1, 2),(1, 4),(1, 5),(2, 6),(2, 7),(3, 5),(3, 6),(3, 7)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 8),(0, 9),(1, 2),(1, 3),(1, 5),(2, 6),(2, 7),(3, 6),(3, 7),(4, 5)],[],[(0, 8),(0, 4),(0, 1),(0, 9),(1, 2),(1, 3),(1, 5),(2, 6),(2, 7),(3, 6),(3, 7),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 8),(0, 9),(1, 2),(1, 3),(1, 5),(2, 6),(2, 7),(3, 5),(3, 6),(4, 7)],[],[(0, 8),(0, 4),(0, 1),(0, 9),(1, 2),(1, 3),(1, 5),(2, 6),(2, 7),(3, 5),(3, 6),(4, 7)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 8),(0, 9),(1, 2),(1, 3),(1, 5),(2, 6),(2, 7),(3, 4),(3, 6),(5, 7)],[],[(0, 8),(0, 4),(0, 1),(0, 9),(1, 2),(1, 3),(1, 5),(2, 6),(2, 7),(3, 4),(3, 6),(5, 7)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 8),(0, 9),(1, 2),(1, 3),(1, 5),(2, 6),(2, 7),(3, 4),(3, 5),(6, 7)],[],[(0, 8),(0, 4),(0, 1),(0, 9),(1, 2),(1, 3),(1, 5),(2, 6),(2, 7),(3, 4),(3, 5),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 8),(0, 9),(1, 2),(1, 3),(1, 5),(2, 5),(2, 6),(3, 6),(3, 7),(4, 7)],[],[(0, 8),(0, 4),(0, 1),(0, 9),(1, 2),(1, 3),(1, 5),(2, 5),(2, 6),(3, 6),(3, 7),(4, 7)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 8),(0, 9),(1, 2),(1, 3),(1, 5),(2, 5),(2, 6),(3, 4),(3, 7),(6, 7)],[],[(0, 8),(0, 4),(0, 1),(0, 9),(1, 2),(1, 3),(1, 5),(2, 5),(2, 6),(3, 4),(3, 7),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 8),(0, 9),(1, 2),(1, 3),(1, 5),(2, 4),(2, 6),(3, 6),(3, 7),(5, 7)],[],[(0, 8),(0, 4),(0, 1),(0, 9),(1, 2),(1, 3),(1, 5),(2, 4),(2, 6),(3, 6),(3, 7),(5, 7)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 8),(0, 9),(1, 2),(1, 3),(1, 5),(2, 4),(2, 6),(3, 5),(3, 7),(6, 7)],[],[(0, 8),(0, 4),(0, 1),(0, 9),(1, 2),(1, 3),(1, 5),(2, 4),(2, 6),(3, 5),(3, 7),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 8),(0, 9),(1, 2),(1, 3),(1, 5),(2, 4),(2, 5),(3, 6),(3, 7),(6, 7)],[],[(0, 8),(0, 4),(0, 1),(0, 9),(1, 2),(1, 3),(1, 5),(2, 4),(2, 5),(3, 6),(3, 7),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 8),(0, 9),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(3, 5),(3, 7),(6, 7)],[],[(0, 8),(0, 4),(0, 1),(0, 9),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(3, 5),(3, 7),(6, 7)]⟩]
theorem R011N064 : EFLQuadHall.Node [[true,false,false,true,false,false,false,true,true,false,false,false]] 12 [9,6,6,5,4,4,4,3,3,0,0,0] [3,3,3,1,2,2,2,0,0,0,0,0] [4,3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N064plans <;> decide +kernel
def R011N066plans : List Cert := [
]
theorem R011N066 : EFLQuadHall.Node [[true,false,false,true,true,false,false,true,false,false,false,false],[false,false,false,false,true,true,false,true,false,false,false]] 11 [12,12,10,10,9,9,6,5,0,0,0] [3,3,1,1,1,1,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N066plans <;> decide +kernel
def R011N067plans : List Cert := [
]
theorem R011N067 : EFLQuadHall.Node [[true,false,false,true,true,false,false,true,false,false,false,false],[false,false,true,false,true,false,false,true,false,false,false]] 11 [12,12,11,10,9,8,6,5,0,0,0] [3,3,0,1,1,2,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N067plans <;> decide +kernel
def R011N068plans : List Cert := [
]
theorem R011N068 : EFLQuadHall.Node [[true,false,false,true,true,false,false,true,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false]] 11 [12,12,11,10,9,9,6,4,0,0,0] [3,3,0,1,1,1,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N068plans <;> decide +kernel
def R011N069plans : List Cert := [
]
theorem R011N069 : EFLQuadHall.Node [[true,false,false,true,true,false,false,true,false,false,false,false],[false,false,true,true,false,false,false,true,false,false,false]] 11 [12,12,11,11,8,8,6,5,0,0,0] [3,3,0,0,2,2,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N069plans <;> decide +kernel
def R011N070plans : List Cert := [
]
theorem R011N070 : EFLQuadHall.Node [[true,false,false,true,true,false,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false]] 11 [12,12,11,11,9,8,6,4,0,0,0] [3,3,0,0,1,2,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N070plans <;> decide +kernel
def R011N071plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 8),(1, 2),(1, 6),(1, 9),(2, 6),(2, 7),(3, 4),(3, 5),(3, 7)],[],[(0, 8),(0, 4),(0, 1),(0, 5),(1, 2),(1, 6),(1, 9),(2, 6),(2, 7),(3, 4),(3, 5),(3, 7)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 8),(1, 2),(1, 6),(1, 9),(2, 4),(2, 7),(3, 5),(3, 6),(3, 7)],[],[(0, 8),(0, 4),(0, 1),(0, 5),(1, 2),(1, 6),(1, 9),(2, 4),(2, 7),(3, 5),(3, 6),(3, 7)]⟩]
theorem R011N071 : EFLQuadHall.Node [[true,false,false,true,true,false,false,true,false,false,false,false],[true,false,false,false,true,false,false,true,false,false,false]] 11 [13,12,10,10,9,8,6,5,0,0,0] [2,3,1,1,1,2,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N071plans <;> decide +kernel
def R011N072plans : List Cert := [
]
theorem R011N072 : EFLQuadHall.Node [[true,false,false,true,true,false,false,true,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false]] 11 [13,12,10,10,9,9,6,4,0,0,0] [2,3,1,1,1,1,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N072plans <;> decide +kernel
end EFLQuadHallTree
