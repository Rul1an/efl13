module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R019N008plans : List Cert := [
]
theorem R019N008 : EFLQuadHall.Node [[true,true,false,false,false,true,true,false,false,false,false,false],[false,false,true,false,false,false,true,true,false,false,false]] 11 [18,16,9,8,6,6,5,5,0,0,0] [3,4,1,2,0,0,0,0,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N008plans <;> decide +kernel
def R019N009plans : List Cert := [
]
theorem R019N009 : EFLQuadHall.Node [[true,true,false,false,false,true,true,false,false,false,false,false],[false,false,true,true,false,false,true,false,false,false,false]] 11 [18,16,9,9,6,6,5,4,0,0,0] [3,4,1,1,0,0,0,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N009plans <;> decide +kernel
def R019N010plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 3),(1, 8),(1, 9),(2, 3),(2, 4),(2, 5),(3, 4),(3, 5)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 8),(1, 3),(1, 9),(2, 3),(2, 4),(2, 5),(3, 4),(3, 5)]⟩]
theorem R019N010 : EFLQuadHall.Node [[true,true,false,false,false,true,true,false,false,false,false,false],[false,true,false,false,false,false,true,true,false,false,false]] 11 [18,17,8,8,6,6,5,5,0,0,0] [3,3,2,2,0,0,0,0,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N010plans <;> decide +kernel
def R019N011plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 3),(1, 4),(1, 8),(2, 3),(2, 5),(2, 9),(3, 4),(3, 5)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 4),(1, 3),(1, 8),(2, 3),(2, 5),(2, 9),(3, 4),(3, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 3),(1, 4),(1, 8),(2, 3),(2, 4),(2, 5),(3, 5),(3, 9)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 4),(1, 3),(1, 8),(2, 3),(2, 4),(2, 5),(3, 5),(3, 9)]⟩]
theorem R019N011 : EFLQuadHall.Node [[true,true,false,false,false,true,true,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false]] 11 [18,17,9,8,6,6,5,4,0,0,0] [3,3,1,2,0,0,0,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N011plans <;> decide +kernel
def R019N012plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 3),(1, 4),(1, 5),(2, 3),(2, 8),(2, 9),(3, 4),(3, 5)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 4),(1, 3),(1, 5),(2, 3),(2, 8),(2, 9),(3, 4),(3, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 8),(3, 5),(3, 9)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 4),(1, 3),(1, 5),(2, 3),(2, 4),(2, 8),(3, 5),(3, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 8),(3, 9)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 4),(1, 3),(1, 5),(2, 3),(2, 4),(2, 5),(3, 8),(3, 9)]⟩]
theorem R019N012 : EFLQuadHall.Node [[true,true,false,false,false,true,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [18,17,9,9,6,6,4,4,0,0,0] [3,3,1,1,0,0,1,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N012plans <;> decide +kernel
def R019N013plans : List Cert := [
]
theorem R019N013 : EFLQuadHall.Node [[true,true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false]] 11 [19,16,8,8,6,6,5,5,0,0,0] [2,4,2,2,0,0,0,0,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N013plans <;> decide +kernel
def R019N014plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 2),(1, 4),(1, 8),(2, 3),(2, 5),(3, 4),(3, 5),(3, 9)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 2),(1, 4),(1, 8),(2, 3),(2, 5),(3, 4),(3, 5),(3, 9)]⟩]
theorem R019N014 : EFLQuadHall.Node [[true,true,false,false,false,true,true,false,false,false,false,false],[true,false,true,false,false,false,true,false,false,false,false]] 11 [19,16,9,8,6,6,5,4,0,0,0] [2,4,1,2,0,0,0,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N014plans <;> decide +kernel
def R019N015plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 2),(1, 4),(1, 5),(2, 3),(2, 8),(3, 4),(3, 5),(3, 9)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 3),(2, 8),(3, 4),(3, 5),(3, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 6),(0, 7),(1, 2),(1, 4),(1, 5),(2, 3),(2, 4),(3, 5),(3, 8),(3, 9)],[],[(0, 6),(0, 7),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 3),(2, 4),(3, 5),(3, 8),(3, 9)]⟩]
theorem R019N015 : EFLQuadHall.Node [[true,true,false,false,false,true,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [19,16,9,9,6,6,4,4,0,0,0] [2,4,1,1,0,0,1,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N015plans <;> decide +kernel
end EFLQuadHallTree
