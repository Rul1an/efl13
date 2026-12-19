module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R016N031plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 6),(1, 3),(1, 4),(1, 7),(2, 3),(2, 4),(2, 5),(2, 8),(4, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 5),(0, 6),(1, 4),(2, 3),(2, 4),(2, 5),(2, 8),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 6),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 7),(2, 8),(4, 6)],[],[(2, 7),(2, 3),(0, 3),(0, 5),(0, 1),(0, 6),(1, 3),(1, 4),(1, 5),(2, 4),(2, 8),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 6),(1, 2),(1, 4),(1, 7),(2, 3),(2, 4),(2, 8),(3, 5),(4, 6)],[],[(1, 7),(1, 4),(0, 1),(0, 3),(0, 5),(0, 6),(1, 2),(2, 3),(2, 4),(2, 8),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 6),(1, 2),(1, 3),(1, 7),(2, 3),(2, 4),(2, 8),(4, 5),(4, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 5),(0, 6),(1, 2),(2, 3),(2, 4),(2, 8),(4, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(2, 4),(2, 7),(2, 8),(3, 5),(4, 6)],[],[(2, 7),(2, 4),(1, 2),(1, 3),(0, 1),(0, 3),(0, 5),(0, 6),(1, 4),(2, 8),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(2, 3),(2, 7),(2, 8),(4, 5),(4, 6)],[],[(2, 7),(2, 3),(0, 3),(0, 5),(0, 1),(0, 6),(1, 2),(1, 3),(1, 4),(2, 8),(4, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(2, 7),(4, 5),(6, 8)],[],[(2, 7),(2, 3),(0, 3),(0, 5),(0, 1),(0, 6),(1, 2),(1, 3),(1, 4),(2, 4),(4, 5),(6, 8)]⟩]
theorem R016N031 : EFLQuadHall.Node [[true,false,true,false,true,true,false,false,false,false,false,false]] 12 [9,8,7,6,5,5,2,2,0,0,0,0] [3,4,2,3,1,1,1,1,0,0,0,0] [4,4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N031plans <;> decide +kernel
def R016N033plans : List Cert := [
]
theorem R016N033 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[false,false,false,true,true,false,true,false,false,false,false]] 11 [16,14,14,9,9,6,5,0,0,0,0] [4,2,2,1,1,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N033plans <;> decide +kernel
def R016N034plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 3),(1, 5),(1, 8),(2, 3),(2, 4),(2, 5),(2, 6),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 8),(2, 3),(2, 4),(2, 5),(2, 6),(4, 6)]⟩]
theorem R016N034 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[false,true,false,true,false,false,true,false,false,false,false]] 11 [16,15,14,9,8,6,5,0,0,0,0] [4,1,2,1,2,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N034plans <;> decide +kernel
def R016N035plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 3),(1, 5),(1, 6),(2, 3),(2, 4),(2, 5),(2, 8),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 6),(2, 3),(2, 4),(2, 5),(2, 8),(4, 6)]⟩]
theorem R016N035 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false]] 11 [16,15,14,9,9,6,4,0,0,0,0] [4,1,2,1,1,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N035plans <;> decide +kernel
def R016N036plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 3),(1, 4),(1, 8),(2, 3),(2, 4),(2, 5),(2, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 4),(1, 8),(2, 3),(2, 4),(2, 5),(2, 6),(5, 6)]⟩]
theorem R016N036 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false]] 11 [16,15,15,8,8,6,5,0,0,0,0] [4,1,1,2,2,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N036plans <;> decide +kernel
def R016N037plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 3),(1, 4),(1, 5),(2, 3),(2, 5),(2, 6),(2, 8),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 4),(1, 5),(2, 3),(2, 5),(2, 6),(2, 8),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 6),(2, 8),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 6),(2, 8),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(2, 6),(6, 8)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(2, 6),(6, 8)]⟩]
theorem R016N037 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [16,15,15,9,8,6,4,0,0,0,0] [4,1,1,1,2,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N037plans <;> decide +kernel
def R016N038plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 5),(1, 8),(2, 3),(2, 4),(2, 6),(3, 6),(4, 5)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 5),(1, 2),(1, 8),(2, 3),(2, 4),(2, 6),(3, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 5),(1, 8),(2, 3),(2, 4),(2, 6),(3, 5),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 5),(1, 2),(1, 8),(2, 3),(2, 4),(2, 6),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 5),(1, 8),(2, 3),(2, 4),(2, 5),(3, 6),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 5),(1, 2),(1, 8),(2, 3),(2, 4),(2, 5),(3, 6),(4, 6)]⟩]
theorem R016N038 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,true,false,false,false,false]] 11 [17,14,14,9,8,6,5,0,0,0,0] [3,2,2,1,2,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N038plans <;> decide +kernel
def R016N039plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 5),(1, 6),(2, 3),(2, 4),(2, 8),(3, 5),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 5),(1, 2),(1, 6),(2, 3),(2, 4),(2, 8),(3, 5),(4, 6)]⟩]
theorem R016N039 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [17,14,14,9,9,6,4,0,0,0,0] [3,2,2,1,1,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N039plans <;> decide +kernel
end EFLQuadHallTree
