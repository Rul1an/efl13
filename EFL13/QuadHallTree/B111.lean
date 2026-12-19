module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R012N009plans : List Cert := [
]
theorem R012N009 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false]] 11 [15,14,14,10,9,9,5,0,0,0,0] [1,2,2,1,1,1,0,0,0,0,0] [3,3,3,2,2,2,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R012N009plans <;> decide +kernel
def R012N010plans : List Cert := [
]
theorem R012N010 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,true,true,false,true,false,false,false,false]] 11 [15,14,14,11,9,8,5,0,0,0,0] [1,2,2,0,1,2,0,0,0,0,0] [3,3,3,2,2,2,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R012N010plans <;> decide +kernel
def R012N011plans : List Cert := [
]
theorem R012N011 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,true,true,true,false,false,false,false,false]] 11 [15,14,14,11,9,9,4,0,0,0,0] [1,2,2,0,1,1,1,0,0,0,0] [3,3,3,2,2,2,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R012N011plans <;> decide +kernel
def R012N012plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 8),(2, 7),(3, 7),(4, 5),(4, 6)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(2, 7),(3, 7),(4, 5),(4, 6)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 8),(2, 7),(3, 6),(4, 5),(4, 7)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(2, 7),(3, 6),(4, 5),(4, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 8),(2, 7),(3, 5),(4, 6),(4, 7)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(2, 7),(3, 5),(4, 6),(4, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 8),(2, 6),(3, 7),(4, 5),(4, 7)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(2, 6),(3, 7),(4, 5),(4, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 8),(2, 5),(3, 7),(4, 6),(4, 7)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(2, 5),(3, 7),(4, 6),(4, 7)]⟩]
theorem R012N012 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,true,false,false,false,false]] 11 [15,15,14,10,9,8,5,0,0,0,0] [1,1,2,1,1,2,0,0,0,0,0] [3,3,3,2,2,2,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R012N012plans <;> decide +kernel
def R012N013plans : List Cert := [
]
theorem R012N013 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,true,false,false,false,false,false]] 11 [15,15,14,10,9,9,4,0,0,0,0] [1,1,2,1,1,1,1,0,0,0,0] [3,3,3,2,2,2,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R012N013plans <;> decide +kernel
def R012N014plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 5),(1, 8),(2, 6),(3, 7),(4, 6),(4, 7)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 5),(2, 6),(3, 7),(4, 6),(4, 7)]⟩]
theorem R012N014 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,false,true,false,false,true,false,false,false,false]] 11 [15,15,14,11,8,8,5,0,0,0,0] [1,1,2,0,2,2,0,0,0,0,0] [3,3,3,2,2,2,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R012N014plans <;> decide +kernel
def R012N015plans : List Cert := [
]
theorem R012N015 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,false,true,true,false,false,false,false,false,false]] 11 [15,15,14,11,9,8,4,0,0,0,0] [1,1,2,0,1,2,1,0,0,0,0] [3,3,3,2,2,2,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R012N015plans <;> decide +kernel
def R012N016plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 8),(2, 6),(3, 7),(4, 7),(5, 6)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(2, 6),(3, 7),(4, 7),(5, 6)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 8),(2, 6),(3, 7),(4, 6),(5, 7)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(2, 6),(3, 7),(4, 6),(5, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 8),(2, 6),(3, 7),(4, 5),(6, 7)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(2, 6),(3, 7),(4, 5),(6, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 8),(2, 6),(3, 6),(4, 7),(5, 7)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(2, 6),(3, 6),(4, 7),(5, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 8),(2, 6),(3, 5),(4, 7),(6, 7)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(2, 6),(3, 5),(4, 7),(6, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 8),(2, 5),(3, 6),(4, 7),(6, 7)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(2, 5),(3, 6),(4, 7),(6, 7)]⟩]
theorem R012N016 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,true,false,false,false,false]] 11 [15,15,15,10,8,8,5,0,0,0,0] [1,1,1,1,2,2,0,0,0,0,0] [3,3,3,2,2,2,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R012N016plans <;> decide +kernel
end EFLQuadHallTree
