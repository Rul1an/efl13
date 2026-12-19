module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R015N007plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 3),(1, 5),(1, 6),(1, 9),(2, 3),(2, 4),(2, 5),(2, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(1, 6),(1, 9),(2, 3),(2, 4),(2, 5),(2, 6)]⟩]
theorem R015N007 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[false,true,false,true,true,false,false,true,false,false,false]] 11 [16,15,10,9,9,6,6,5,0,0,0] [4,1,1,1,1,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N007plans <;> decide +kernel
def R015N008plans : List Cert := [
]
theorem R015N008 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[false,true,true,true,false,false,false,true,false,false,false]] 11 [16,15,11,9,8,6,6,5,0,0,0] [4,1,0,1,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N008plans <;> decide +kernel
def R015N009plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 3),(1, 4),(1, 5),(1, 6),(2, 3),(2, 5),(2, 6),(2, 9)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 4),(1, 5),(1, 6),(2, 3),(2, 5),(2, 6),(2, 9)]⟩]
theorem R015N009 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[false,true,true,true,true,false,false,false,false,false,false]] 11 [16,15,11,9,9,6,6,4,0,0,0] [4,1,0,1,1,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N009plans <;> decide +kernel
def R015N010plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 6),(1, 9),(2, 3),(2, 5),(2, 6),(3, 4)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 9),(1, 5),(1, 2),(1, 6),(2, 3),(2, 5),(2, 6),(3, 4)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 6),(1, 9),(2, 3),(2, 4),(2, 5),(3, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 9),(1, 5),(1, 2),(1, 6),(2, 3),(2, 4),(2, 5),(3, 6)]⟩]
theorem R015N010 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[true,false,false,true,true,false,false,true,false,false,false]] 11 [17,14,10,9,9,6,6,5,0,0,0] [3,2,1,1,1,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N010plans <;> decide +kernel
def R015N011plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 4),(1, 5),(1, 9),(2, 3),(2, 5),(2, 6),(3, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 4),(1, 5),(1, 2),(1, 9),(2, 3),(2, 5),(2, 6),(3, 6)]⟩]
theorem R015N011 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[true,false,true,true,false,false,false,true,false,false,false]] 11 [17,14,11,9,8,6,6,5,0,0,0] [3,2,0,1,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N011plans <;> decide +kernel
def R015N012plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 4),(1, 5),(1, 6),(2, 3),(2, 5),(2, 9),(3, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 4),(1, 5),(1, 2),(1, 6),(2, 3),(2, 5),(2, 9),(3, 6)]⟩]
theorem R015N012 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[true,false,true,true,true,false,false,false,false,false,false]] 11 [17,14,11,9,9,6,6,4,0,0,0] [3,2,0,1,1,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N012plans <;> decide +kernel
def R015N013plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(1, 9),(2, 4),(2, 5),(2, 6),(3, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(1, 2),(1, 9),(2, 4),(2, 5),(2, 6),(3, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(1, 9),(2, 3),(2, 5),(2, 6),(4, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(1, 2),(1, 9),(2, 3),(2, 5),(2, 6),(4, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(1, 9),(2, 3),(2, 4),(2, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(1, 2),(1, 9),(2, 3),(2, 4),(2, 6),(5, 6)]⟩]
theorem R015N013 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[true,true,false,true,false,false,false,true,false,false,false]] 11 [17,15,10,9,8,6,6,5,0,0,0] [3,1,1,1,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N013plans <;> decide +kernel
def R015N014plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(1, 6),(2, 5),(2, 6),(2, 9),(3, 4)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(1, 2),(1, 6),(2, 5),(2, 6),(2, 9),(3, 4)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(1, 6),(2, 4),(2, 5),(2, 9),(3, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(1, 2),(1, 6),(2, 4),(2, 5),(2, 9),(3, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(1, 6),(2, 3),(2, 5),(2, 9),(4, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(1, 2),(1, 6),(2, 3),(2, 5),(2, 9),(4, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(1, 6),(2, 3),(2, 5),(2, 6),(4, 9)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(1, 2),(1, 6),(2, 3),(2, 5),(2, 6),(4, 9)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(1, 6),(2, 3),(2, 4),(2, 9),(5, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(1, 2),(1, 6),(2, 3),(2, 4),(2, 9),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(1, 6),(2, 3),(2, 4),(2, 5),(6, 9)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(1, 2),(1, 6),(2, 3),(2, 4),(2, 5),(6, 9)]⟩]
theorem R015N014 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[true,true,false,true,true,false,false,false,false,false,false]] 11 [17,15,10,9,9,6,6,4,0,0,0] [3,1,1,1,1,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N014plans <;> decide +kernel
end EFLQuadHallTree
