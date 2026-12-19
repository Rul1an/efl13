module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R010N015plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(1, 7),(1, 9),(1, 10),(2, 3),(2, 6),(2, 7),(4, 5)],[],[(0, 8),(0, 3),(0, 4),(0, 5),(1, 9),(1, 6),(1, 7),(1, 10),(2, 3),(2, 6),(2, 7),(4, 5)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(1, 7),(1, 9),(1, 10),(2, 3),(2, 4),(2, 6),(5, 7)],[],[(0, 8),(0, 3),(0, 4),(0, 5),(1, 9),(1, 6),(1, 7),(1, 10),(2, 3),(2, 4),(2, 6),(5, 7)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(1, 7),(1, 9),(1, 10),(2, 3),(2, 4),(2, 5),(6, 7)],[],[(0, 8),(0, 3),(0, 4),(0, 5),(1, 9),(1, 6),(1, 7),(1, 10),(2, 3),(2, 4),(2, 5),(6, 7)]⟩]
theorem R010N015 : EFLQuadHall.Node [[false,false,true,true,true,false,false,true,false,false,false,false],[false,false,false,false,true,true,false,true,true,false,false]] 11 [12,10,10,10,9,9,6,5,5,0,0] [3,1,1,1,1,1,0,0,0,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N015plans <;> decide +kernel
def R010N016plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 8),(1, 3),(1, 6),(1, 9),(1, 10),(2, 4),(2, 6),(2, 7),(5, 7)],[],[(0, 8),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(1, 9),(1, 10),(2, 4),(2, 6),(2, 7),(5, 7)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 8),(1, 3),(1, 6),(1, 9),(1, 10),(2, 4),(2, 5),(2, 7),(6, 7)],[],[(0, 8),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(1, 9),(1, 10),(2, 4),(2, 5),(2, 7),(6, 7)]⟩]
theorem R010N016 : EFLQuadHall.Node [[false,false,true,true,true,false,false,true,false,false,false,false],[false,true,false,false,true,false,false,true,true,false,false]] 11 [12,11,10,10,9,8,6,5,5,0,0] [3,0,1,1,1,2,0,0,0,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N016plans <;> decide +kernel
def R010N017plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 8),(1, 3),(1, 6),(1, 7),(1, 9),(2, 4),(2, 6),(2, 7),(5, 10)],[],[(0, 8),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(1, 7),(1, 9),(2, 4),(2, 6),(2, 7),(5, 10)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 8),(1, 3),(1, 6),(1, 7),(1, 9),(2, 4),(2, 5),(2, 6),(7, 10)],[],[(0, 8),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(1, 7),(1, 9),(2, 4),(2, 5),(2, 6),(7, 10)]⟩]
theorem R010N017 : EFLQuadHall.Node [[false,false,true,true,true,false,false,true,false,false,false,false],[false,true,false,false,true,true,false,true,false,false,false]] 11 [12,11,10,10,9,9,6,5,4,0,0] [3,0,1,1,1,1,0,0,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N017plans <;> decide +kernel
def R010N018plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 8),(1, 3),(1, 4),(1, 9),(1, 10),(2, 5),(2, 6),(2, 7),(6, 7)],[],[(0, 8),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 9),(1, 10),(2, 5),(2, 6),(2, 7),(6, 7)]⟩]
theorem R010N018 : EFLQuadHall.Node [[false,false,true,true,true,false,false,true,false,false,false,false],[false,true,true,false,false,false,false,true,true,false,false]] 11 [12,11,11,10,8,8,6,5,5,0,0] [3,0,0,1,2,2,0,0,0,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N018plans <;> decide +kernel
def R010N019plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 8),(1, 3),(1, 4),(1, 6),(1, 9),(2, 5),(2, 6),(2, 7),(7, 10)],[],[(0, 8),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 6),(1, 9),(2, 5),(2, 6),(2, 7),(7, 10)]⟩]
theorem R010N019 : EFLQuadHall.Node [[false,false,true,true,true,false,false,true,false,false,false,false],[false,true,true,false,true,false,false,true,false,false,false]] 11 [12,11,11,10,9,8,6,5,4,0,0] [3,0,0,1,1,2,0,0,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N019plans <;> decide +kernel
def R010N020plans : List Cert := [
]
theorem R010N020 : EFLQuadHall.Node [[false,false,true,true,true,false,false,true,false,false,false,false],[false,true,true,false,true,true,false,false,false,false,false]] 11 [12,11,11,10,9,9,6,4,4,0,0] [3,0,0,1,1,1,0,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N020plans <;> decide +kernel
def R010N021plans : List Cert := [
]
theorem R010N021 : EFLQuadHall.Node [[false,false,true,true,true,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,true,false,false,false]] 11 [12,11,11,11,8,8,6,5,4,0,0] [3,0,0,0,2,2,0,0,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N021plans <;> decide +kernel
def R010N022plans : List Cert := [
]
theorem R010N022 : EFLQuadHall.Node [[false,false,true,true,true,false,false,true,false,false,false,false],[false,true,true,true,true,false,false,false,false,false,false]] 11 [12,11,11,11,9,8,6,4,4,0,0] [3,0,0,0,1,2,0,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N022plans <;> decide +kernel
end EFLQuadHallTree
