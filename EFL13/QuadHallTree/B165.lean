module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R016N007plans : List Cert := [
.peel ⟨[(0, 1),(0, 5),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(2, 6),(3, 6),(4, 5)],[],[(0, 7),(0, 5),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 3),(2, 4),(2, 6),(3, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 5),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(2, 6),(3, 5),(4, 6)],[],[(0, 7),(0, 5),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 3),(2, 4),(2, 6),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 5),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(2, 5),(3, 6),(4, 6)],[],[(0, 7),(0, 5),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 3),(2, 4),(2, 5),(3, 6),(4, 6)]⟩]
theorem R016N007 : EFLQuadHall.Node [[true,false,false,false,true,false,true,true,false,false,false,false]] 12 [9,8,6,6,5,4,3,3,0,0,0,0] [3,4,3,3,1,2,0,0,0,0,0,0] [4,4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N007plans <;> decide +kernel
def R016N008plans : List Cert := [
.peel ⟨[(0, 1),(0, 5),(0, 6),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(2, 8),(3, 5),(4, 6)],[],[(0, 7),(0, 5),(0, 1),(0, 6),(1, 3),(1, 2),(1, 4),(2, 3),(2, 4),(2, 8),(3, 5),(4, 6)]⟩]
theorem R016N008 : EFLQuadHall.Node [[true,false,false,false,true,true,true,false,false,false,false,false]] 12 [9,8,6,6,5,5,3,2,0,0,0,0] [3,4,3,3,1,1,0,1,0,0,0,0] [4,4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N008plans <;> decide +kernel
def R016N009plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(2, 6),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(2, 6),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 4),(1, 5),(2, 3),(2, 4),(2, 6),(3, 6),(4, 5)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 4),(1, 2),(1, 5),(2, 3),(2, 4),(2, 6),(3, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 4),(1, 5),(2, 3),(2, 4),(2, 6),(3, 5),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 4),(1, 2),(1, 5),(2, 3),(2, 4),(2, 6),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 6),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 4),(1, 2),(1, 5),(2, 3),(2, 4),(2, 5),(3, 6),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(2, 6),(4, 5),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 2),(1, 5),(2, 3),(2, 4),(2, 6),(4, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 4),(2, 5),(2, 6),(3, 5),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 4),(2, 5),(2, 6),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(2, 6),(4, 5),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 3),(2, 5),(2, 6),(4, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(2, 5),(4, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 3),(2, 4),(2, 5),(4, 6),(5, 6)]⟩]
theorem R016N009 : EFLQuadHall.Node [[true,false,true,false,false,false,true,true,false,false,false,false]] 12 [9,8,7,6,4,4,3,3,0,0,0,0] [3,4,2,3,2,2,0,0,0,0,0,0] [4,4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N009plans <;> decide +kernel
def R016N011plans : List Cert := [
]
theorem R016N011 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false],[false,false,false,true,true,false,true,false,false,false,false]] 11 [16,14,12,11,9,6,5,0,0,0,0] [4,2,3,0,1,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N011plans <;> decide +kernel
def R016N012plans : List Cert := [
]
theorem R016N012 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false],[false,false,true,false,true,false,true,false,false,false,false]] 11 [16,14,13,10,9,6,5,0,0,0,0] [4,2,2,1,1,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N012plans <;> decide +kernel
def R016N013plans : List Cert := [
]
theorem R016N013 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,true,false,false,false,false]] 11 [16,14,13,11,8,6,5,0,0,0,0] [4,2,2,0,2,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N013plans <;> decide +kernel
def R016N014plans : List Cert := [
]
theorem R016N014 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false]] 11 [16,14,13,11,9,6,4,0,0,0,0] [4,2,2,0,1,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N014plans <;> decide +kernel
def R016N015plans : List Cert := [
]
theorem R016N015 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false],[false,true,false,false,true,false,true,false,false,false,false]] 11 [16,15,12,10,9,6,5,0,0,0,0] [4,1,3,1,1,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N015plans <;> decide +kernel
end EFLQuadHallTree
