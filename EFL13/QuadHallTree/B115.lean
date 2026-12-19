module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R014N005plans : List Cert := [
]
theorem R014N005 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[false,true,false,true,false,false,false,true,true,false,false]] 11 [16,11,10,9,8,6,6,5,5,0,0] [4,0,1,1,2,0,0,0,0,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N005plans <;> decide +kernel
def R014N006plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 3),(1, 5),(1, 6),(1, 9),(2, 4),(2, 5),(2, 6),(2, 10)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(1, 6),(1, 9),(2, 4),(2, 5),(2, 6),(2, 10)]⟩]
theorem R014N006 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[false,true,false,true,true,false,false,true,false,false,false]] 11 [16,11,10,9,9,6,6,5,4,0,0] [4,0,1,1,1,0,0,0,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N006plans <;> decide +kernel
def R014N007plans : List Cert := [
]
theorem R014N007 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[false,true,true,false,false,false,false,true,true,false,false]] 11 [16,11,11,8,8,6,6,5,5,0,0] [4,0,0,2,2,0,0,0,0,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N007plans <;> decide +kernel
def R014N008plans : List Cert := [
]
theorem R014N008 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[false,true,true,true,false,false,false,true,false,false,false]] 11 [16,11,11,9,8,6,6,5,4,0,0] [4,0,0,1,2,0,0,0,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N008plans <;> decide +kernel
def R014N009plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 3),(1, 4),(1, 5),(1, 6),(2, 5),(2, 6),(2, 9),(2, 10)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 4),(1, 5),(1, 6),(2, 5),(2, 6),(2, 9),(2, 10)]⟩]
theorem R014N009 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[false,true,true,true,true,false,false,false,false,false,false]] 11 [16,11,11,9,9,6,6,4,4,0,0] [4,0,0,1,1,0,0,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N009plans <;> decide +kernel
def R014N010plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 9),(1, 10),(2, 3),(2, 5),(2, 6),(4, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 9),(1, 5),(1, 2),(1, 10),(2, 3),(2, 5),(2, 6),(4, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 9),(1, 10),(2, 3),(2, 4),(2, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 9),(1, 5),(1, 2),(1, 10),(2, 3),(2, 4),(2, 6),(5, 6)]⟩]
theorem R014N010 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[true,false,false,true,false,false,false,true,true,false,false]] 11 [17,10,10,9,8,6,6,5,5,0,0] [3,1,1,1,2,0,0,0,0,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N010plans <;> decide +kernel
def R014N011plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 6),(1, 9),(2, 5),(2, 6),(2, 10),(3, 4)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 9),(1, 5),(1, 2),(1, 6),(2, 5),(2, 6),(2, 10),(3, 4)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 6),(1, 9),(2, 3),(2, 5),(2, 10),(4, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 9),(1, 5),(1, 2),(1, 6),(2, 3),(2, 5),(2, 10),(4, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 6),(1, 9),(2, 3),(2, 5),(2, 6),(4, 10)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 9),(1, 5),(1, 2),(1, 6),(2, 3),(2, 5),(2, 6),(4, 10)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 6),(1, 9),(2, 3),(2, 4),(2, 10),(5, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 9),(1, 5),(1, 2),(1, 6),(2, 3),(2, 4),(2, 10),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 6),(1, 9),(2, 3),(2, 4),(2, 5),(6, 10)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 9),(1, 5),(1, 2),(1, 6),(2, 3),(2, 4),(2, 5),(6, 10)]⟩]
theorem R014N011 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[true,false,false,true,true,false,false,true,false,false,false]] 11 [17,10,10,9,9,6,6,5,4,0,0] [3,1,1,1,1,0,0,0,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N011plans <;> decide +kernel
def R014N012plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 9),(1, 10),(2, 4),(2, 5),(2, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 9),(1, 2),(1, 10),(2, 4),(2, 5),(2, 6),(5, 6)]⟩]
theorem R014N012 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[true,true,false,false,false,false,false,true,true,false,false]] 11 [17,11,10,8,8,6,6,5,5,0,0] [3,0,1,2,2,0,0,0,0,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N012plans <;> decide +kernel
end EFLQuadHallTree
