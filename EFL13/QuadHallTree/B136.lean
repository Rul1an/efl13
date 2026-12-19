module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R015N039plans : List Cert := [
]
theorem R015N039 : EFLQuadHall.Node [[true,false,false,true,false,false,true,true,false,false,false,false],[false,false,false,true,true,false,false,true,false,false,false]] 11 [16,12,10,9,9,6,6,5,0,0,0] [4,3,1,1,1,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N039plans <;> decide +kernel
def R015N040plans : List Cert := [
]
theorem R015N040 : EFLQuadHall.Node [[true,false,false,true,false,false,true,true,false,false,false,false],[false,false,true,true,false,false,false,true,false,false,false]] 11 [16,12,11,9,8,6,6,5,0,0,0] [4,3,0,1,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N040plans <;> decide +kernel
def R015N041plans : List Cert := [
]
theorem R015N041 : EFLQuadHall.Node [[true,false,false,true,false,false,true,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false]] 11 [16,12,11,9,9,6,6,4,0,0,0] [4,3,0,1,1,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N041plans <;> decide +kernel
def R015N042plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 3),(1, 5),(1, 9),(2, 3),(2, 4),(2, 5),(2, 6),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 5),(1, 9),(2, 3),(2, 4),(2, 5),(2, 6),(3, 6)]⟩]
theorem R015N042 : EFLQuadHall.Node [[true,false,false,true,false,false,true,true,false,false,false,false],[false,true,false,true,false,false,false,true,false,false,false]] 11 [16,13,10,9,8,6,6,5,0,0,0] [4,2,1,1,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N042plans <;> decide +kernel
def R015N043plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 3),(1, 5),(1, 6),(2, 3),(2, 5),(2, 6),(2, 9),(3, 4)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 5),(1, 6),(2, 3),(2, 5),(2, 6),(2, 9),(3, 4)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 3),(1, 5),(1, 6),(2, 3),(2, 4),(2, 5),(2, 9),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 5),(1, 6),(2, 3),(2, 4),(2, 5),(2, 9),(3, 6)]⟩]
theorem R015N043 : EFLQuadHall.Node [[true,false,false,true,false,false,true,true,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false]] 11 [16,13,10,9,9,6,6,4,0,0,0] [4,2,1,1,1,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N043plans <;> decide +kernel
def R015N044plans : List Cert := [
]
theorem R015N044 : EFLQuadHall.Node [[true,false,false,true,false,false,true,true,false,false,false,false],[false,true,true,false,false,false,false,true,false,false,false]] 11 [16,13,11,8,8,6,6,5,0,0,0] [4,2,0,2,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N044plans <;> decide +kernel
def R015N045plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 3),(1, 4),(1, 5),(2, 3),(2, 5),(2, 6),(2, 9),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 4),(1, 5),(2, 3),(2, 5),(2, 6),(2, 9),(3, 6)]⟩]
theorem R015N045 : EFLQuadHall.Node [[true,false,false,true,false,false,true,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [16,13,11,9,8,6,6,4,0,0,0] [4,2,0,1,2,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N045plans <;> decide +kernel
def R015N046plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 9),(2, 3),(2, 5),(2, 6),(3, 4),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 5),(1, 2),(1, 9),(2, 3),(2, 5),(2, 6),(3, 4),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 9),(2, 3),(2, 4),(2, 6),(3, 5),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 5),(1, 2),(1, 9),(2, 3),(2, 4),(2, 6),(3, 5),(3, 6)]⟩]
theorem R015N046 : EFLQuadHall.Node [[true,false,false,true,false,false,true,true,false,false,false,false],[true,false,false,true,false,false,false,true,false,false,false]] 11 [17,12,10,9,8,6,6,5,0,0,0] [3,3,1,1,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N046plans <;> decide +kernel
end EFLQuadHallTree
