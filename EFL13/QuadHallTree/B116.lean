module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B114
public import EFL13.QuadHallTree.B115
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R014N013plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(1, 9),(2, 5),(2, 6),(2, 10),(4, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(1, 2),(1, 9),(2, 5),(2, 6),(2, 10),(4, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(1, 9),(2, 4),(2, 6),(2, 10),(5, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(1, 2),(1, 9),(2, 4),(2, 6),(2, 10),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(1, 9),(2, 4),(2, 5),(2, 6),(6, 10)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(1, 2),(1, 9),(2, 4),(2, 5),(2, 6),(6, 10)]⟩]
theorem R014N013 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[true,true,false,true,false,false,false,true,false,false,false]] 11 [17,11,10,9,8,6,6,5,4,0,0] [3,0,1,1,2,0,0,0,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N013plans <;> decide +kernel
def R014N014plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(1, 6),(2, 5),(2, 9),(2, 10),(4, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(1, 2),(1, 6),(2, 5),(2, 9),(2, 10),(4, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(1, 6),(2, 5),(2, 6),(2, 9),(4, 10)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(1, 2),(1, 6),(2, 5),(2, 6),(2, 9),(4, 10)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(1, 6),(2, 4),(2, 9),(2, 10),(5, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(1, 2),(1, 6),(2, 4),(2, 9),(2, 10),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(1, 6),(2, 4),(2, 5),(2, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(1, 2),(1, 6),(2, 4),(2, 5),(2, 9),(6, 10)]⟩]
theorem R014N014 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[true,true,false,true,true,false,false,false,false,false,false]] 11 [17,11,10,9,9,6,6,4,4,0,0] [3,0,1,1,1,0,0,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N014plans <;> decide +kernel
def R014N015plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(1, 9),(2, 5),(2, 6),(2, 10),(5, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 4),(1, 2),(1, 9),(2, 5),(2, 6),(2, 10),(5, 6)]⟩]
theorem R014N015 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[true,true,true,false,false,false,false,true,false,false,false]] 11 [17,11,11,8,8,6,6,5,4,0,0] [3,0,0,2,2,0,0,0,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N015plans <;> decide +kernel
def R014N016plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(1, 5),(2, 6),(2, 9),(2, 10),(5, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 4),(1, 2),(1, 5),(2, 6),(2, 9),(2, 10),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(1, 5),(2, 5),(2, 6),(2, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 4),(1, 2),(1, 5),(2, 5),(2, 6),(2, 9),(6, 10)]⟩]
theorem R014N016 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] 11 [17,11,11,9,8,6,6,4,4,0,0] [3,0,0,1,2,0,0,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N016plans <;> decide +kernel
theorem R014N003 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false]] 12 [8,8,5,5,4,4,3,3,2,2,0,0] [4,4,1,1,2,2,0,0,1,1,0,0] [4,4,2,2,2,2,1,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,true,false,false,true,true,false,false],[false,true,false,true,false,false,false,true,true,false,false],[false,true,false,true,true,false,false,true,false,false,false],[false,true,true,false,false,false,false,true,true,false,false],[false,true,true,true,false,false,false,true,false,false,false],[false,true,true,true,true,false,false,false,false,false,false],[true,false,false,true,false,false,false,true,true,false,false],[true,false,false,true,true,false,false,true,false,false,false],[true,true,false,false,false,false,false,true,true,false,false],[true,true,false,true,false,false,false,true,false,false,false],[true,true,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,true,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R014N004,R014N005,R014N006,R014N007,R014N008,R014N009,R014N010,R014N011,R014N012,R014N013,R014N014,R014N015,R014N016,True.intro⟩
def R014N018plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 6),(1, 8),(1, 9),(1, 10),(2, 3),(2, 4),(2, 5),(2, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 8),(1, 6),(1, 9),(1, 10),(2, 3),(2, 4),(2, 5),(2, 6)]⟩]
theorem R014N018 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[false,false,false,false,true,false,true,true,true,false,false]] 11 [16,10,10,10,9,6,5,5,5,0,0] [4,1,1,1,1,0,0,0,0,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N018plans <;> decide +kernel
def R014N019plans : List Cert := [
]
theorem R014N019 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[false,true,false,false,false,false,true,true,true,false,false]] 11 [16,11,10,10,8,6,5,5,5,0,0] [4,0,1,1,2,0,0,0,0,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N019plans <;> decide +kernel
def R014N020plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 3),(1, 6),(1, 8),(1, 9),(2, 4),(2, 5),(2, 6),(2, 10)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(1, 8),(1, 9),(2, 4),(2, 5),(2, 6),(2, 10)]⟩]
theorem R014N020 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[false,true,false,false,true,false,true,true,false,false,false]] 11 [16,11,10,10,9,6,5,5,4,0,0] [4,0,1,1,1,0,0,0,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N020plans <;> decide +kernel
end EFLQuadHallTree
