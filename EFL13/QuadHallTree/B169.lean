module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B168
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R016N040plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 8),(2, 4),(2, 5),(2, 6),(3, 5),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 8),(2, 4),(2, 5),(2, 6),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 8),(2, 3),(2, 5),(2, 6),(4, 5),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 8),(2, 3),(2, 5),(2, 6),(4, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 8),(2, 3),(2, 4),(2, 5),(4, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 8),(2, 3),(2, 4),(2, 5),(4, 6),(5, 6)]⟩]
theorem R016N040 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false]] 11 [17,15,14,8,8,6,5,0,0,0,0] [3,1,2,2,2,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N040plans <;> decide +kernel
def R016N041plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 4),(2, 6),(2, 8),(3, 6),(4, 5)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 4),(2, 6),(2, 8),(3, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 4),(2, 6),(2, 8),(3, 5),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 4),(2, 6),(2, 8),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 4),(2, 5),(2, 8),(3, 6),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 4),(2, 5),(2, 8),(3, 6),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 6),(2, 8),(4, 5),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 3),(2, 6),(2, 8),(4, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(2, 8),(4, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 3),(2, 4),(2, 8),(4, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(2, 6),(4, 6),(5, 8)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 3),(2, 4),(2, 6),(4, 6),(5, 8)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(2, 6),(4, 5),(6, 8)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 3),(2, 4),(2, 6),(4, 5),(6, 8)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(2, 5),(4, 6),(6, 8)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 3),(2, 4),(2, 5),(4, 6),(6, 8)]⟩]
theorem R016N041 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [17,15,14,9,8,6,4,0,0,0,0] [3,1,2,1,2,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N041plans <;> decide +kernel
def R016N042plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(2, 8),(3, 5),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 4),(2, 5),(2, 6),(2, 8),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(2, 8),(4, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 4),(2, 3),(2, 5),(2, 8),(4, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(2, 6),(4, 5),(6, 8)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 4),(2, 3),(2, 5),(2, 6),(4, 5),(6, 8)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(2, 5),(5, 6),(6, 8)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 4),(2, 3),(2, 4),(2, 5),(5, 6),(6, 8)]⟩]
theorem R016N042 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [17,15,15,8,8,6,4,0,0,0,0] [3,1,1,2,2,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N042plans <;> decide +kernel
theorem R016N032 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false]] 12 [9,8,7,7,4,4,3,2,0,0,0,0] [3,4,2,2,2,2,0,1,0,0,0,0] [4,4,3,3,2,2,1,1,0,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,true,false,true,false,false,false,false],[false,true,false,true,false,false,true,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R016N033,R016N034,R016N035,R016N036,R016N037,R016N038,R016N039,R016N040,R016N041,R016N042,True.intro⟩
def R016N044plans : List Cert := [
]
theorem R016N044 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false]] 11 [16,14,14,10,9,5,5,0,0,0,0] [4,2,2,1,1,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N044plans <;> decide +kernel
def R016N045plans : List Cert := [
]
theorem R016N045 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false,false]] 11 [16,14,14,11,8,5,5,0,0,0,0] [4,2,2,0,2,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N045plans <;> decide +kernel
def R016N046plans : List Cert := [
]
theorem R016N046 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false]] 11 [16,14,14,11,9,5,4,0,0,0,0] [4,2,2,0,1,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N046plans <;> decide +kernel
def R016N047plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 7),(1, 8),(2, 3),(2, 4),(2, 5),(2, 6),(4, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(1, 8),(2, 3),(2, 4),(2, 5),(2, 6),(4, 6)]⟩]
theorem R016N047 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false]] 11 [16,15,14,10,8,5,5,0,0,0,0] [4,1,2,1,2,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N047plans <;> decide +kernel
end EFLQuadHallTree
