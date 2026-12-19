module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B131
public import EFL13.QuadHallTree.B132
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R015N015plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(1, 9),(2, 3),(2, 5),(2, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 4),(1, 2),(1, 9),(2, 3),(2, 5),(2, 6),(5, 6)]⟩]
theorem R015N015 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[true,true,true,false,false,false,false,true,false,false,false]] 11 [17,15,11,8,8,6,6,5,0,0,0] [3,1,0,2,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N015plans <;> decide +kernel
def R015N016plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(1, 5),(2, 5),(2, 6),(2, 9),(3, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 4),(1, 2),(1, 5),(2, 5),(2, 6),(2, 9),(3, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(1, 5),(2, 3),(2, 6),(2, 9),(5, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 4),(1, 2),(1, 5),(2, 3),(2, 6),(2, 9),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(1, 5),(2, 3),(2, 5),(2, 6),(6, 9)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 3),(1, 4),(1, 2),(1, 5),(2, 3),(2, 5),(2, 6),(6, 9)]⟩]
theorem R015N016 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] 11 [17,15,11,9,8,6,6,4,0,0,0] [3,1,0,1,2,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N016plans <;> decide +kernel
theorem R015N005 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false]] 12 [8,8,7,5,4,4,3,3,2,0,0,0] [4,4,2,1,2,2,0,0,1,0,0,0] [4,4,3,2,2,2,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,true,true,true,false,false,true,false,false,false],[false,true,false,true,true,false,false,true,false,false,false],[false,true,true,true,false,false,false,true,false,false,false],[false,true,true,true,true,false,false,false,false,false,false],[true,false,false,true,true,false,false,true,false,false,false],[true,false,true,true,false,false,false,true,false,false,false],[true,false,true,true,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,true,false,false,false],[true,true,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,true,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R015N006,R015N007,R015N008,R015N009,R015N010,R015N011,R015N012,R015N013,R015N014,R015N015,R015N016,True.intro⟩
def R015N018plans : List Cert := [
]
theorem R015N018 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[false,false,true,false,true,false,true,true,false,false,false]] 11 [16,14,11,10,9,6,5,5,0,0,0] [4,2,0,1,1,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N018plans <;> decide +kernel
def R015N019plans : List Cert := [
]
theorem R015N019 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,true,true,false,false,false]] 11 [16,14,11,11,8,6,5,5,0,0,0] [4,2,0,0,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N019plans <;> decide +kernel
def R015N020plans : List Cert := [
]
theorem R015N020 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[false,false,true,true,true,false,true,false,false,false,false]] 11 [16,14,11,11,9,6,5,4,0,0,0] [4,2,0,0,1,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N020plans <;> decide +kernel
def R015N021plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 3),(1, 6),(1, 8),(1, 9),(2, 3),(2, 4),(2, 5),(2, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(1, 8),(1, 9),(2, 3),(2, 4),(2, 5),(2, 6)]⟩]
theorem R015N021 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[false,true,false,false,true,false,true,true,false,false,false]] 11 [16,15,10,10,9,6,5,5,0,0,0] [4,1,1,1,1,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N021plans <;> decide +kernel
def R015N022plans : List Cert := [
]
theorem R015N022 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[false,true,true,false,false,false,true,true,false,false,false]] 11 [16,15,11,10,8,6,5,5,0,0,0] [4,1,0,1,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N022plans <;> decide +kernel
end EFLQuadHallTree
