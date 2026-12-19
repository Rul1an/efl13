module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B091
public import EFL13.QuadHallTree.B092
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R011N017plans : List Cert := [
]
theorem R011N017 : EFLQuadHall.Node [[false,true,false,true,true,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,true,false,false,false]] 11 [15,12,11,11,8,8,6,5,0,0,0] [1,3,0,0,2,2,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N017plans <;> decide +kernel
def R011N018plans : List Cert := [
]
theorem R011N018 : EFLQuadHall.Node [[false,true,false,true,true,false,false,true,false,false,false,false],[true,false,true,true,true,false,false,false,false,false,false]] 11 [15,12,11,11,9,8,6,4,0,0,0] [1,3,0,0,1,2,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N018plans <;> decide +kernel
def R011N019plans : List Cert := [
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 6),(1, 9),(2, 7),(3, 6),(3, 7),(4, 5)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 9),(2, 7),(3, 6),(3, 7),(4, 5)]⟩,
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 6),(1, 9),(2, 7),(3, 4),(3, 7),(5, 6)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 9),(2, 7),(3, 4),(3, 7),(5, 6)]⟩,
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 6),(1, 9),(2, 7),(3, 4),(3, 6),(5, 7)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 9),(2, 7),(3, 4),(3, 6),(5, 7)]⟩,
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 6),(1, 9),(2, 7),(3, 4),(3, 5),(6, 7)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 9),(2, 7),(3, 4),(3, 5),(6, 7)]⟩,
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 6),(1, 9),(2, 6),(3, 4),(3, 7),(5, 7)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 9),(2, 6),(3, 4),(3, 7),(5, 7)]⟩,
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 6),(1, 9),(2, 4),(3, 6),(3, 7),(5, 7)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 9),(2, 4),(3, 6),(3, 7),(5, 7)]⟩,
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 6),(1, 9),(2, 4),(3, 5),(3, 7),(6, 7)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 9),(2, 4),(3, 5),(3, 7),(6, 7)]⟩]
theorem R011N019 : EFLQuadHall.Node [[false,true,false,true,true,false,false,true,false,false,false,false],[true,true,false,false,true,false,false,true,false,false,false]] 11 [15,13,10,10,9,8,6,5,0,0,0] [1,2,1,1,1,2,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N019plans <;> decide +kernel
def R011N020plans : List Cert := [
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 6),(1, 7),(2, 6),(3, 4),(3, 7),(5, 9)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 7),(2, 6),(3, 4),(3, 7),(5, 9)]⟩,
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 6),(1, 7),(2, 6),(3, 4),(3, 5),(7, 9)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 7),(2, 6),(3, 4),(3, 5),(7, 9)]⟩,
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 6),(1, 7),(2, 4),(3, 6),(3, 7),(5, 9)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 7),(2, 4),(3, 6),(3, 7),(5, 9)]⟩,
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 6),(1, 7),(2, 4),(3, 5),(3, 6),(7, 9)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 7),(2, 4),(3, 5),(3, 6),(7, 9)]⟩]
theorem R011N020 : EFLQuadHall.Node [[false,true,false,true,true,false,false,true,false,false,false,false],[true,true,false,false,true,true,false,false,false,false,false]] 11 [15,13,10,10,9,9,6,4,0,0,0] [1,2,1,1,1,1,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N020plans <;> decide +kernel
def R011N021plans : List Cert := [
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 4),(1, 9),(2, 6),(3, 6),(3, 7),(5, 7)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 9),(2, 6),(3, 6),(3, 7),(5, 7)]⟩,
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 4),(1, 9),(2, 6),(3, 5),(3, 7),(6, 7)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 9),(2, 6),(3, 5),(3, 7),(6, 7)]⟩,
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 4),(1, 9),(2, 5),(3, 6),(3, 7),(6, 7)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 9),(2, 5),(3, 6),(3, 7),(6, 7)]⟩]
theorem R011N021 : EFLQuadHall.Node [[false,true,false,true,true,false,false,true,false,false,false,false],[true,true,true,false,false,false,false,true,false,false,false]] 11 [15,13,11,10,8,8,6,5,0,0,0] [1,2,0,1,2,2,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N021plans <;> decide +kernel
def R011N022plans : List Cert := [
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 4),(1, 6),(2, 7),(3, 6),(3, 7),(5, 9)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 6),(2, 7),(3, 6),(3, 7),(5, 9)]⟩,
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 4),(1, 6),(2, 7),(3, 5),(3, 7),(6, 9)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 6),(2, 7),(3, 5),(3, 7),(6, 9)]⟩,
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 4),(1, 6),(2, 7),(3, 5),(3, 6),(7, 9)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 6),(2, 7),(3, 5),(3, 6),(7, 9)]⟩,
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 4),(1, 6),(2, 6),(3, 5),(3, 7),(7, 9)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 6),(2, 6),(3, 5),(3, 7),(7, 9)]⟩,
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 4),(1, 6),(2, 5),(3, 6),(3, 7),(7, 9)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 6),(2, 5),(3, 6),(3, 7),(7, 9)]⟩]
theorem R011N022 : EFLQuadHall.Node [[false,true,false,true,true,false,false,true,false,false,false,false],[true,true,true,false,true,false,false,false,false,false,false]] 11 [15,13,11,10,9,8,6,4,0,0,0] [1,2,0,1,1,2,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N022plans <;> decide +kernel
def R011N023plans : List Cert := [
.peel ⟨[(0, 2),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 4),(1, 5),(2, 6),(3, 6),(3, 7),(7, 9)],[],[(0, 8),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 5),(2, 6),(3, 6),(3, 7),(7, 9)]⟩]
theorem R011N023 : EFLQuadHall.Node [[false,true,false,true,true,false,false,true,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] 11 [15,13,11,11,8,8,6,4,0,0,0] [1,2,0,0,2,2,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N023plans <;> decide +kernel
theorem R011N005 : EFLQuadHall.Node [[false,true,false,true,true,false,false,true,false,false,false,false]] 12 [8,7,6,5,5,4,4,3,2,0,0,0] [4,2,3,1,1,2,2,0,1,0,0,0] [4,3,3,2,2,2,2,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,true,false,true,true,false,true,false,false,false],[false,false,true,true,true,false,false,true,false,false,false],[false,false,true,true,true,true,false,false,false,false,false],[false,true,false,false,true,true,false,true,false,false,false],[false,true,true,false,true,false,false,true,false,false,false],[false,true,true,false,true,true,false,false,false,false,false],[false,true,true,true,false,false,false,true,false,false,false],[false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,true,true,false,true,false,false,false],[true,false,true,false,true,false,false,true,false,false,false],[true,false,true,false,true,true,false,false,false,false,false],[true,false,true,true,false,false,false,true,false,false,false],[true,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,true,false,false,true,false,false,false],[true,true,false,false,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,true,false,false,false],[true,true,true,false,true,false,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R011N006,R011N007,R011N008,R011N009,R011N010,R011N011,R011N012,R011N013,R011N014,R011N015,R011N016,R011N017,R011N018,R011N019,R011N020,R011N021,R011N022,R011N023,True.intro⟩
end EFLQuadHallTree
