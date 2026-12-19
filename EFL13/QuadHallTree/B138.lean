module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R015N055plans : List Cert := [
]
theorem R015N055 : EFLQuadHall.Node [[true,false,false,true,true,false,true,false,false,false,false,false],[false,false,true,false,false,false,true,true,false,false,false]] 11 [16,12,11,10,8,6,5,5,0,0,0] [4,3,0,1,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N055plans <;> decide +kernel
def R015N056plans : List Cert := [
]
theorem R015N056 : EFLQuadHall.Node [[true,false,false,true,true,false,true,false,false,false,false,false],[false,false,true,false,true,false,true,false,false,false,false]] 11 [16,12,11,10,9,6,5,4,0,0,0] [4,3,0,1,1,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N056plans <;> decide +kernel
def R015N057plans : List Cert := [
]
theorem R015N057 : EFLQuadHall.Node [[true,false,false,true,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,true,false,false,false,false]] 11 [16,12,11,11,8,6,5,4,0,0,0] [4,3,0,0,2,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N057plans <;> decide +kernel
def R015N058plans : List Cert := [
]
theorem R015N058 : EFLQuadHall.Node [[true,false,false,true,true,false,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false]] 11 [16,12,11,11,9,6,4,4,0,0,0] [4,3,0,0,1,0,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N058plans <;> decide +kernel
def R015N059plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 7),(1, 3),(1, 8),(1, 9),(2, 3),(2, 4),(2, 5),(2, 6),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 5),(1, 3),(1, 8),(1, 9),(2, 3),(2, 4),(2, 5),(2, 6),(3, 6)]⟩]
theorem R015N059 : EFLQuadHall.Node [[true,false,false,true,true,false,true,false,false,false,false,false],[false,true,false,false,false,false,true,true,false,false,false]] 11 [16,13,10,10,8,6,5,5,0,0,0] [4,2,1,1,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N059plans <;> decide +kernel
def R015N060plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 7),(1, 3),(1, 6),(1, 8),(2, 3),(2, 4),(2, 6),(2, 9),(3, 5)],[],[(0, 7),(0, 4),(0, 1),(0, 5),(1, 3),(1, 6),(1, 8),(2, 3),(2, 4),(2, 6),(2, 9),(3, 5)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 7),(1, 3),(1, 6),(1, 8),(2, 3),(2, 4),(2, 5),(2, 9),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 5),(1, 3),(1, 6),(1, 8),(2, 3),(2, 4),(2, 5),(2, 9),(3, 6)]⟩]
theorem R015N060 : EFLQuadHall.Node [[true,false,false,true,true,false,true,false,false,false,false,false],[false,true,false,false,true,false,true,false,false,false,false]] 11 [16,13,10,10,9,6,5,4,0,0,0] [4,2,1,1,1,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N060plans <;> decide +kernel
def R015N061plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 7),(1, 3),(1, 4),(1, 8),(2, 3),(2, 5),(2, 6),(2, 9),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 5),(1, 3),(1, 4),(1, 8),(2, 3),(2, 5),(2, 6),(2, 9),(3, 6)]⟩]
theorem R015N061 : EFLQuadHall.Node [[true,false,false,true,true,false,true,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false]] 11 [16,13,11,10,8,6,5,4,0,0,0] [4,2,0,1,2,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N061plans <;> decide +kernel
def R015N062plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 7),(1, 3),(1, 4),(1, 6),(2, 3),(2, 6),(2, 8),(2, 9),(3, 5)],[],[(0, 7),(0, 4),(0, 1),(0, 5),(1, 3),(1, 4),(1, 6),(2, 3),(2, 6),(2, 8),(2, 9),(3, 5)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 7),(1, 3),(1, 4),(1, 6),(2, 3),(2, 5),(2, 8),(2, 9),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 5),(1, 3),(1, 4),(1, 6),(2, 3),(2, 5),(2, 8),(2, 9),(3, 6)]⟩]
theorem R015N062 : EFLQuadHall.Node [[true,false,false,true,true,false,true,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false]] 11 [16,13,11,10,9,6,4,4,0,0,0] [4,2,0,1,1,0,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N062plans <;> decide +kernel
end EFLQuadHallTree
