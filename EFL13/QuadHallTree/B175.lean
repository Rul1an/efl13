module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R016N088plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 3),(1, 7),(1, 8),(2, 3),(2, 4),(2, 6),(4, 5),(4, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 5),(1, 8),(2, 3),(2, 4),(2, 6),(4, 5),(4, 6)]⟩]
theorem R016N088 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false]] 11 [18,15,12,10,8,5,5,0,0,0,0] [3,1,3,1,2,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N088plans <;> decide +kernel
def R016N089plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 3),(1, 6),(1, 7),(2, 3),(2, 4),(2, 8),(4, 5),(4, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 5),(1, 6),(2, 3),(2, 4),(2, 8),(4, 5),(4, 6)]⟩]
theorem R016N089 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false]] 11 [18,15,12,10,9,5,4,0,0,0,0] [3,1,3,1,1,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N089plans <;> decide +kernel
def R016N090plans : List Cert := [
]
theorem R016N090 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false]] 11 [18,15,12,11,8,5,4,0,0,0,0] [3,1,3,0,2,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N090plans <;> decide +kernel
def R016N091plans : List Cert := [
]
theorem R016N091 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false]] 11 [18,15,12,11,9,4,4,0,0,0,0] [3,1,3,0,1,1,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N091plans <;> decide +kernel
def R016N092plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 3),(1, 4),(1, 7),(2, 4),(2, 6),(2, 8),(3, 6),(4, 5)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 5),(1, 4),(2, 4),(2, 6),(2, 8),(3, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 3),(1, 4),(1, 7),(2, 4),(2, 6),(2, 8),(3, 5),(4, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 5),(1, 4),(2, 4),(2, 6),(2, 8),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 3),(1, 4),(1, 7),(2, 4),(2, 5),(2, 8),(3, 6),(4, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 5),(1, 4),(2, 4),(2, 5),(2, 8),(3, 6),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 3),(1, 4),(1, 7),(2, 3),(2, 6),(2, 8),(4, 5),(4, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 5),(1, 4),(2, 3),(2, 6),(2, 8),(4, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 3),(1, 4),(1, 7),(2, 3),(2, 4),(2, 8),(4, 6),(5, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 5),(1, 4),(2, 3),(2, 4),(2, 8),(4, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 3),(1, 4),(1, 7),(2, 3),(2, 4),(2, 6),(4, 6),(5, 8)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 5),(1, 4),(2, 3),(2, 4),(2, 6),(4, 6),(5, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 3),(1, 4),(1, 7),(2, 3),(2, 4),(2, 6),(4, 5),(6, 8)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 5),(1, 4),(2, 3),(2, 4),(2, 6),(4, 5),(6, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 3),(1, 4),(1, 7),(2, 3),(2, 4),(2, 5),(4, 6),(6, 8)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 5),(1, 4),(2, 3),(2, 4),(2, 5),(4, 6),(6, 8)]⟩]
theorem R016N092 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false]] 11 [18,15,13,10,8,5,4,0,0,0,0] [3,1,2,1,2,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N092plans <;> decide +kernel
def R016N093plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 3),(1, 4),(1, 6),(2, 4),(2, 7),(2, 8),(3, 6),(4, 5)],[],[(2, 7),(2, 4),(0, 2),(0, 3),(0, 1),(0, 5),(1, 3),(1, 4),(1, 6),(2, 8),(3, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 3),(1, 4),(1, 6),(2, 4),(2, 7),(2, 8),(3, 5),(4, 6)],[],[(2, 7),(2, 4),(0, 2),(0, 3),(0, 1),(0, 5),(1, 3),(1, 4),(1, 6),(2, 8),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 3),(1, 4),(1, 6),(2, 3),(2, 7),(2, 8),(4, 5),(4, 6)],[],[(2, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 5),(1, 3),(1, 4),(1, 6),(2, 8),(4, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 3),(1, 4),(1, 6),(2, 3),(2, 4),(2, 7),(4, 6),(5, 8)],[],[(2, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 5),(1, 3),(1, 4),(1, 6),(2, 4),(4, 6),(5, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 3),(1, 4),(1, 6),(2, 3),(2, 4),(2, 7),(4, 5),(6, 8)],[],[(2, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 5),(1, 3),(1, 4),(1, 6),(2, 4),(4, 5),(6, 8)]⟩]
theorem R016N093 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false]] 11 [18,15,13,10,9,4,4,0,0,0,0] [3,1,2,1,1,1,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N093plans <;> decide +kernel
def R016N094plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 3),(1, 4),(1, 5),(2, 4),(2, 7),(2, 8),(3, 6),(4, 6)],[],[(2, 7),(2, 4),(0, 2),(0, 3),(0, 1),(0, 5),(1, 3),(1, 4),(1, 5),(2, 8),(3, 6),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 7),(4, 6),(6, 8)],[],[(2, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 5),(1, 3),(1, 4),(1, 5),(2, 4),(4, 6),(6, 8)]⟩]
theorem R016N094 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [18,15,13,11,8,4,4,0,0,0,0] [3,1,2,0,2,1,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N094plans <;> decide +kernel
def R016N095plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 2),(1, 7),(1, 8),(2, 3),(2, 4),(3, 6),(4, 5),(4, 6)],[],[(1, 7),(1, 8),(0, 1),(0, 3),(0, 2),(0, 5),(1, 2),(2, 3),(2, 4),(3, 6),(4, 5),(4, 6)]⟩]
theorem R016N095 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false]] 11 [19,14,12,10,8,5,5,0,0,0,0] [2,2,3,1,2,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N095plans <;> decide +kernel
end EFLQuadHallTree
