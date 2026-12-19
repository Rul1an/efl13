module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B094
public import EFL13.QuadHallTree.B095
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R011N026 : EFLQuadHall.Node [[false,true,true,true,false,false,false,true,false,false,false,false]] 12 [8,7,7,5,4,4,4,3,2,0,0,0] [4,2,2,1,2,2,2,0,1,0,0,0] [4,3,3,2,2,2,2,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,true,true,false,true,false,false,false],[false,false,true,true,true,false,false,true,false,false,false],[false,false,true,true,true,true,false,false,false,false,false],[true,false,false,true,true,false,false,true,false,false,false],[true,false,false,true,true,true,false,false,false,false,false],[true,false,true,true,false,false,false,true,false,false,false],[true,false,true,true,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,true,false,false,false],[true,true,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,true,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R011N027,R011N028,R011N029,R011N030,R011N031,R011N032,R011N033,R011N034,R011N035,R011N039,R011N040,True.intro⟩
def R011N042plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(1, 8),(1, 9),(2, 6),(2, 7),(3, 4),(3, 5)],[],[(1, 8),(1, 6),(1, 7),(1, 9),(2, 6),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 4),(3, 5)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(1, 8),(1, 9),(2, 4),(2, 6),(3, 5),(3, 7)],[],[(1, 8),(1, 6),(1, 7),(1, 9),(2, 4),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 5),(3, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(1, 8),(1, 9),(2, 4),(2, 5),(3, 6),(3, 7)],[],[(1, 8),(1, 6),(1, 7),(1, 9),(2, 4),(0, 2),(0, 3),(0, 4),(0, 5),(2, 5),(3, 6),(3, 7)]⟩]
theorem R011N042 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,true,false,false,false]] 11 [14,14,10,10,9,9,5,5,0,0,0] [2,2,1,1,1,1,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N042plans <;> decide +kernel
def R011N043plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 4),(1, 6),(1, 8),(1, 9),(2, 6),(2, 7),(3, 5),(3, 7)],[],[(1, 8),(1, 4),(0, 4),(0, 2),(0, 3),(0, 5),(1, 6),(1, 9),(2, 6),(2, 7),(3, 5),(3, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 4),(1, 6),(1, 8),(1, 9),(2, 5),(2, 7),(3, 6),(3, 7)],[],[(1, 8),(1, 4),(0, 4),(0, 2),(0, 3),(0, 5),(1, 6),(1, 9),(2, 5),(2, 7),(3, 6),(3, 7)]⟩]
theorem R011N043 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,true,false,true,false,true,true,false,false,false]] 11 [14,14,11,10,9,8,5,5,0,0,0] [2,2,0,1,1,2,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N043plans <;> decide +kernel
def R011N044plans : List Cert := [
]
theorem R011N044 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,true,false,false,false,false]] 11 [14,14,11,10,9,9,5,4,0,0,0] [2,2,0,1,1,1,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N044plans <;> decide +kernel
def R011N045plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 4),(1, 5),(1, 8),(1, 9),(2, 6),(2, 7),(3, 6),(3, 7)],[],[(1, 8),(1, 4),(0, 4),(0, 2),(0, 3),(0, 5),(1, 5),(1, 9),(2, 6),(2, 7),(3, 6),(3, 7)]⟩]
theorem R011N045 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,true,true,false,false,true,true,false,false,false]] 11 [14,14,11,11,8,8,5,5,0,0,0] [2,2,0,0,2,2,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N045plans <;> decide +kernel
def R011N046plans : List Cert := [
]
theorem R011N046 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,true,true,true,false,true,false,false,false,false]] 11 [14,14,11,11,9,8,5,4,0,0,0] [2,2,0,0,1,2,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N046plans <;> decide +kernel
def R011N047plans : List Cert := [
]
theorem R011N047 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[false,false,true,true,true,true,false,false,false,false,false]] 11 [14,14,11,11,9,9,4,4,0,0,0] [2,2,0,0,1,1,1,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N047plans <;> decide +kernel
def R011N048plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 8),(1, 9),(2, 7),(3, 6),(3, 7),(4, 5)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 9),(2, 7),(3, 6),(3, 7),(4, 5)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 8),(1, 9),(2, 7),(3, 4),(3, 7),(5, 6)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 9),(2, 7),(3, 4),(3, 7),(5, 6)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 8),(1, 9),(2, 7),(3, 4),(3, 6),(5, 7)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 9),(2, 7),(3, 4),(3, 6),(5, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 8),(1, 9),(2, 7),(3, 4),(3, 5),(6, 7)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 9),(2, 7),(3, 4),(3, 5),(6, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 8),(1, 9),(2, 6),(3, 4),(3, 7),(5, 7)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 9),(2, 6),(3, 4),(3, 7),(5, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 8),(1, 9),(2, 4),(3, 6),(3, 7),(5, 7)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 9),(2, 4),(3, 6),(3, 7),(5, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 8),(1, 9),(2, 4),(3, 5),(3, 7),(6, 7)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 9),(2, 4),(3, 5),(3, 7),(6, 7)]⟩]
theorem R011N048 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,false,true,true,false,false,false]] 11 [15,14,10,10,9,8,5,5,0,0,0] [1,2,1,1,1,2,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N048plans <;> decide +kernel
end EFLQuadHallTree
