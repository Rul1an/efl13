module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R011N009plans : List Cert := [
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 3),(1, 6),(1, 7),(1, 9),(2, 6),(2, 7),(3, 4),(3, 5)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 9),(1, 3),(1, 6),(1, 7),(2, 6),(2, 7),(3, 4),(3, 5)]⟩,
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 3),(1, 6),(1, 7),(1, 9),(2, 4),(2, 6),(3, 5),(3, 7)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 9),(1, 3),(1, 6),(1, 7),(2, 4),(2, 6),(3, 5),(3, 7)]⟩,
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 3),(1, 6),(1, 7),(1, 9),(2, 4),(2, 5),(3, 6),(3, 7)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 9),(1, 3),(1, 6),(1, 7),(2, 4),(2, 5),(3, 6),(3, 7)]⟩]
theorem R011N009 : EFLQuadHall.Node [[false,true,false,true,true,false,false,true,false,false,false,false],[false,true,false,false,true,true,false,true,false,false,false]] 11 [14,13,10,10,9,9,6,5,0,0,0] [2,2,1,1,1,1,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N009plans <;> decide +kernel
def R011N010plans : List Cert := [
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 3),(1, 4),(1, 6),(1, 9),(2, 6),(2, 7),(3, 5),(3, 7)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 4),(1, 3),(1, 6),(1, 9),(2, 6),(2, 7),(3, 5),(3, 7)]⟩,
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 3),(1, 4),(1, 6),(1, 9),(2, 5),(2, 7),(3, 6),(3, 7)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 4),(1, 3),(1, 6),(1, 9),(2, 5),(2, 7),(3, 6),(3, 7)]⟩]
theorem R011N010 : EFLQuadHall.Node [[false,true,false,true,true,false,false,true,false,false,false,false],[false,true,true,false,true,false,false,true,false,false,false]] 11 [14,13,11,10,9,8,6,5,0,0,0] [2,2,0,1,1,2,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N010plans <;> decide +kernel
def R011N011plans : List Cert := [
]
theorem R011N011 : EFLQuadHall.Node [[false,true,false,true,true,false,false,true,false,false,false,false],[false,true,true,false,true,true,false,false,false,false,false]] 11 [14,13,11,10,9,9,6,4,0,0,0] [2,2,0,1,1,1,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N011plans <;> decide +kernel
def R011N012plans : List Cert := [
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 3),(1, 4),(1, 5),(1, 9),(2, 6),(2, 7),(3, 6),(3, 7)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 4),(1, 3),(1, 5),(1, 9),(2, 6),(2, 7),(3, 6),(3, 7)]⟩]
theorem R011N012 : EFLQuadHall.Node [[false,true,false,true,true,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,true,false,false,false]] 11 [14,13,11,11,8,8,6,5,0,0,0] [2,2,0,0,2,2,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N012plans <;> decide +kernel
def R011N013plans : List Cert := [
]
theorem R011N013 : EFLQuadHall.Node [[false,true,false,true,true,false,false,true,false,false,false,false],[false,true,true,true,true,false,false,false,false,false,false]] 11 [14,13,11,11,9,8,6,4,0,0,0] [2,2,0,0,1,2,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N013plans <;> decide +kernel
def R011N014plans : List Cert := [
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 6),(1, 7),(1, 9),(2, 6),(3, 4),(3, 5),(3, 7)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(1, 9),(2, 6),(3, 4),(3, 5),(3, 7)]⟩,
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 6),(1, 7),(1, 9),(2, 4),(3, 5),(3, 6),(3, 7)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(1, 9),(2, 4),(3, 5),(3, 6),(3, 7)]⟩]
theorem R011N014 : EFLQuadHall.Node [[false,true,false,true,true,false,false,true,false,false,false,false],[true,false,false,false,true,true,false,true,false,false,false]] 11 [15,12,10,10,9,9,6,5,0,0,0] [1,3,1,1,1,1,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N014plans <;> decide +kernel
def R011N015plans : List Cert := [
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 4),(1, 6),(1, 9),(2, 7),(3, 5),(3, 6),(3, 7)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 4),(1, 6),(1, 9),(2, 7),(3, 5),(3, 6),(3, 7)]⟩]
theorem R011N015 : EFLQuadHall.Node [[false,true,false,true,true,false,false,true,false,false,false,false],[true,false,true,false,true,false,false,true,false,false,false]] 11 [15,12,11,10,9,8,6,5,0,0,0] [1,3,0,1,1,2,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N015plans <;> decide +kernel
def R011N016plans : List Cert := [
]
theorem R011N016 : EFLQuadHall.Node [[false,true,false,true,true,false,false,true,false,false,false,false],[true,false,true,false,true,true,false,false,false,false,false]] 11 [15,12,11,10,9,9,6,4,0,0,0] [1,3,0,1,1,1,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N016plans <;> decide +kernel
end EFLQuadHallTree
