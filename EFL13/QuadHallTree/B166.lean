module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R016N016plans : List Cert := [
]
theorem R016N016 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false],[false,true,false,true,false,false,true,false,false,false,false]] 11 [16,15,12,11,8,6,5,0,0,0,0] [4,1,3,0,2,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N016plans <;> decide +kernel
def R016N017plans : List Cert := [
]
theorem R016N017 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false]] 11 [16,15,12,11,9,6,4,0,0,0,0] [4,1,3,0,1,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N017plans <;> decide +kernel
def R016N018plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 7),(1, 3),(1, 4),(1, 8),(2, 3),(2, 4),(2, 5),(2, 6),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 5),(1, 3),(1, 4),(1, 8),(2, 3),(2, 4),(2, 5),(2, 6),(4, 6)]⟩]
theorem R016N018 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false]] 11 [16,15,13,10,8,6,5,0,0,0,0] [4,1,2,1,2,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N018plans <;> decide +kernel
def R016N019plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 7),(1, 3),(1, 4),(1, 6),(2, 3),(2, 4),(2, 6),(2, 8),(4, 5)],[],[(0, 7),(0, 3),(0, 1),(0, 5),(1, 3),(1, 4),(1, 6),(2, 3),(2, 4),(2, 6),(2, 8),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 7),(1, 3),(1, 4),(1, 6),(2, 3),(2, 4),(2, 5),(2, 8),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 5),(1, 3),(1, 4),(1, 6),(2, 3),(2, 4),(2, 5),(2, 8),(4, 6)]⟩]
theorem R016N019 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false]] 11 [16,15,13,10,9,6,4,0,0,0,0] [4,1,2,1,1,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N019plans <;> decide +kernel
def R016N020plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 7),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 6),(2, 8),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 5),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 6),(2, 8),(4, 6)]⟩]
theorem R016N020 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [16,15,13,11,8,6,4,0,0,0,0] [4,1,2,0,2,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N020plans <;> decide +kernel
def R016N021plans : List Cert := [
]
theorem R016N021 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false],[true,false,false,false,true,false,true,false,false,false,false]] 11 [17,14,12,10,9,6,5,0,0,0,0] [3,2,3,1,1,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N021plans <;> decide +kernel
def R016N022plans : List Cert := [
]
theorem R016N022 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false],[true,false,false,true,false,false,true,false,false,false,false]] 11 [17,14,12,11,8,6,5,0,0,0,0] [3,2,3,0,2,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N022plans <;> decide +kernel
def R016N023plans : List Cert := [
]
theorem R016N023 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [17,14,12,11,9,6,4,0,0,0,0] [3,2,3,0,1,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N023plans <;> decide +kernel
end EFLQuadHallTree
