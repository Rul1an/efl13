module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R011N105plans : List Cert := [
]
theorem R011N105 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false]] 11 [14,12,11,10,9,9,4,4,0,0,0] [2,3,0,1,1,1,1,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N105plans <;> decide +kernel
def R011N106plans : List Cert := [
]
theorem R011N106 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,true,false,false,true,false,false,false,false]] 11 [14,12,11,11,8,8,5,4,0,0,0] [2,3,0,0,2,2,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N106plans <;> decide +kernel
def R011N107plans : List Cert := [
]
theorem R011N107 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false]] 11 [14,12,11,11,9,8,4,4,0,0,0] [2,3,0,0,1,2,1,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N107plans <;> decide +kernel
def R011N108plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 8),(1, 9),(2, 6),(2, 7),(3, 6),(3, 7),(4, 5)],[],[(1, 8),(1, 3),(0, 1),(0, 2),(0, 4),(0, 5),(1, 9),(2, 6),(2, 7),(3, 6),(3, 7),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 8),(1, 9),(2, 6),(2, 7),(3, 4),(3, 6),(5, 7)],[],[(1, 8),(1, 3),(0, 1),(0, 2),(0, 4),(0, 5),(1, 9),(2, 6),(2, 7),(3, 4),(3, 6),(5, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 8),(1, 9),(2, 6),(2, 7),(3, 4),(3, 5),(6, 7)],[],[(1, 8),(1, 3),(0, 1),(0, 2),(0, 4),(0, 5),(1, 9),(2, 6),(2, 7),(3, 4),(3, 5),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 8),(1, 9),(2, 4),(2, 6),(3, 6),(3, 7),(5, 7)],[],[(1, 8),(1, 3),(0, 1),(0, 2),(0, 4),(0, 5),(1, 9),(2, 4),(2, 6),(3, 6),(3, 7),(5, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 8),(1, 9),(2, 4),(2, 6),(3, 5),(3, 7),(6, 7)],[],[(1, 8),(1, 3),(0, 1),(0, 2),(0, 4),(0, 5),(1, 9),(2, 4),(2, 6),(3, 5),(3, 7),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 8),(1, 9),(2, 4),(2, 5),(3, 6),(3, 7),(6, 7)],[],[(1, 8),(1, 3),(0, 1),(0, 2),(0, 4),(0, 5),(1, 9),(2, 4),(2, 5),(3, 6),(3, 7),(6, 7)]⟩]
theorem R011N108 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,false,false,true,true,false,false,false]] 11 [14,13,10,10,8,8,5,5,0,0,0] [2,2,1,1,2,2,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N108plans <;> decide +kernel
def R011N109plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 6),(1, 8),(2, 6),(2, 7),(3, 4),(3, 7),(5, 9)],[],[(1, 8),(1, 3),(0, 1),(0, 2),(0, 4),(0, 5),(1, 6),(2, 6),(2, 7),(3, 4),(3, 7),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 6),(1, 8),(2, 6),(2, 7),(3, 4),(3, 5),(7, 9)],[],[(1, 8),(1, 3),(0, 1),(0, 2),(0, 4),(0, 5),(1, 6),(2, 6),(2, 7),(3, 4),(3, 5),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 6),(1, 8),(2, 4),(2, 7),(3, 6),(3, 7),(5, 9)],[],[(1, 8),(1, 3),(0, 1),(0, 2),(0, 4),(0, 5),(1, 6),(2, 4),(2, 7),(3, 6),(3, 7),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 6),(1, 8),(2, 4),(2, 7),(3, 5),(3, 7),(6, 9)],[],[(1, 8),(1, 3),(0, 1),(0, 2),(0, 4),(0, 5),(1, 6),(2, 4),(2, 7),(3, 5),(3, 7),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 6),(1, 8),(2, 4),(2, 7),(3, 5),(3, 6),(7, 9)],[],[(1, 8),(1, 3),(0, 1),(0, 2),(0, 4),(0, 5),(1, 6),(2, 4),(2, 7),(3, 5),(3, 6),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 6),(1, 8),(2, 4),(2, 6),(3, 5),(3, 7),(7, 9)],[],[(1, 8),(1, 3),(0, 1),(0, 2),(0, 4),(0, 5),(1, 6),(2, 4),(2, 6),(3, 5),(3, 7),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 6),(1, 8),(2, 4),(2, 5),(3, 6),(3, 7),(7, 9)],[],[(1, 8),(1, 3),(0, 1),(0, 2),(0, 4),(0, 5),(1, 6),(2, 4),(2, 5),(3, 6),(3, 7),(7, 9)]⟩]
theorem R011N109 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,false,true,false,false,false,false]] 11 [14,13,10,10,9,8,5,4,0,0,0] [2,2,1,1,1,2,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N109plans <;> decide +kernel
def R011N110plans : List Cert := [
]
theorem R011N110 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false]] 11 [14,13,10,10,9,9,4,4,0,0,0] [2,2,1,1,1,1,1,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N110plans <;> decide +kernel
def R011N111plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 8),(2, 6),(2, 7),(3, 6),(3, 7),(5, 9)],[],[(1, 8),(1, 3),(0, 1),(0, 2),(0, 4),(0, 5),(1, 4),(2, 6),(2, 7),(3, 6),(3, 7),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 8),(2, 6),(2, 7),(3, 5),(3, 6),(7, 9)],[],[(1, 8),(1, 3),(0, 1),(0, 2),(0, 4),(0, 5),(1, 4),(2, 6),(2, 7),(3, 5),(3, 6),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 8),(2, 5),(2, 6),(3, 6),(3, 7),(7, 9)],[],[(1, 8),(1, 3),(0, 1),(0, 2),(0, 4),(0, 5),(1, 4),(2, 5),(2, 6),(3, 6),(3, 7),(7, 9)]⟩]
theorem R011N111 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false]] 11 [14,13,11,10,8,8,5,4,0,0,0] [2,2,0,1,2,2,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N111plans <;> decide +kernel
def R011N112plans : List Cert := [
]
theorem R011N112 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false]] 11 [14,13,11,10,9,8,4,4,0,0,0] [2,2,0,1,1,2,1,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N112plans <;> decide +kernel
end EFLQuadHallTree
