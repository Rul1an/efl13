module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R016N096plans : List Cert := [
]
theorem R016N096 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false]] 11 [19,14,12,10,9,5,4,0,0,0,0] [2,2,3,1,1,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N096plans <;> decide +kernel
def R016N097plans : List Cert := [
]
theorem R016N097 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false]] 11 [19,14,12,11,8,5,4,0,0,0,0] [2,2,3,0,2,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N097plans <;> decide +kernel
def R016N098plans : List Cert := [
]
theorem R016N098 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [19,14,12,11,9,4,4,0,0,0,0] [2,2,3,0,1,1,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N098plans <;> decide +kernel
def R016N099plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 2),(1, 4),(1, 7),(2, 4),(2, 8),(3, 5),(3, 6),(4, 6)],[],[(1, 7),(1, 4),(0, 1),(0, 3),(0, 2),(0, 5),(1, 2),(2, 4),(2, 8),(3, 5),(3, 6),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 2),(1, 4),(1, 7),(2, 3),(2, 8),(3, 6),(4, 5),(4, 6)],[],[(1, 7),(1, 4),(0, 1),(0, 3),(0, 2),(0, 5),(1, 2),(2, 3),(2, 8),(3, 6),(4, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 2),(1, 4),(1, 7),(2, 3),(2, 4),(3, 6),(4, 6),(5, 8)],[],[(1, 7),(1, 4),(0, 1),(0, 3),(0, 2),(0, 5),(1, 2),(2, 3),(2, 4),(3, 6),(4, 6),(5, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 2),(1, 4),(1, 7),(2, 3),(2, 4),(3, 6),(4, 5),(6, 8)],[],[(1, 7),(1, 4),(0, 1),(0, 3),(0, 2),(0, 5),(1, 2),(2, 3),(2, 4),(3, 6),(4, 5),(6, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 2),(1, 4),(1, 7),(2, 3),(2, 4),(3, 5),(4, 6),(6, 8)],[],[(1, 7),(1, 4),(0, 1),(0, 3),(0, 2),(0, 5),(1, 2),(2, 3),(2, 4),(3, 5),(4, 6),(6, 8)]⟩]
theorem R016N099 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false]] 11 [19,14,13,10,8,5,4,0,0,0,0] [2,2,2,1,2,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N099plans <;> decide +kernel
def R016N100plans : List Cert := [
]
theorem R016N100 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false]] 11 [19,14,13,10,9,4,4,0,0,0,0] [2,2,2,1,1,1,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N100plans <;> decide +kernel
def R016N101plans : List Cert := [
]
theorem R016N101 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [19,14,13,11,8,4,4,0,0,0,0] [2,2,2,0,2,1,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N101plans <;> decide +kernel
def R016N102plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 2),(1, 3),(1, 7),(2, 4),(2, 8),(3, 6),(4, 5),(4, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 5),(1, 2),(2, 4),(2, 8),(3, 6),(4, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 2),(1, 3),(1, 7),(2, 3),(2, 4),(4, 5),(4, 6),(6, 8)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 5),(1, 2),(2, 3),(2, 4),(4, 5),(4, 6),(6, 8)]⟩]
theorem R016N102 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false]] 11 [19,15,12,10,8,5,4,0,0,0,0] [2,1,3,1,2,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N102plans <;> decide +kernel
def R016N103plans : List Cert := [
]
theorem R016N103 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false]] 11 [19,15,12,10,9,4,4,0,0,0,0] [2,1,3,1,1,1,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N103plans <;> decide +kernel
end EFLQuadHallTree
