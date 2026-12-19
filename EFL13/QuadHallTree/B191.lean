module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R020N012plans : List Cert := [
]
theorem R020N012 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false,false]] 11 [18,16,15,8,6,5,5,0,0,0,0] [3,4,1,2,0,0,0,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N012plans <;> decide +kernel
def R020N013plans : List Cert := [
]
theorem R020N013 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false]] 11 [18,16,15,9,6,5,4,0,0,0,0] [3,4,1,1,0,0,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N013plans <;> decide +kernel
def R020N014plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 3),(1, 7),(1, 8),(2, 3),(2, 4),(2, 5),(3, 4),(3, 5)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 7),(1, 3),(1, 8),(2, 3),(2, 4),(2, 5),(3, 4),(3, 5)]⟩]
theorem R020N014 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false]] 11 [18,17,14,8,6,5,5,0,0,0,0] [3,3,2,2,0,0,0,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N014plans <;> decide +kernel
def R020N015plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 3),(1, 5),(1, 7),(2, 3),(2, 4),(2, 8),(3, 4),(3, 5)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 5),(1, 3),(1, 7),(2, 3),(2, 4),(2, 8),(3, 4),(3, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 3),(1, 5),(1, 7),(2, 3),(2, 4),(2, 5),(3, 4),(3, 8)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 5),(1, 3),(1, 7),(2, 3),(2, 4),(2, 5),(3, 4),(3, 8)]⟩]
theorem R020N015 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false]] 11 [18,17,14,9,6,5,4,0,0,0,0] [3,3,2,1,0,0,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N015plans <;> decide +kernel
def R020N016plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 3),(1, 4),(1, 7),(2, 3),(2, 5),(2, 8),(3, 4),(3, 5)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 4),(1, 3),(1, 7),(2, 3),(2, 5),(2, 8),(3, 4),(3, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 3),(1, 4),(1, 7),(2, 3),(2, 4),(2, 5),(3, 5),(3, 8)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 4),(1, 3),(1, 7),(2, 3),(2, 4),(2, 5),(3, 5),(3, 8)]⟩]
theorem R020N016 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false]] 11 [18,17,15,8,6,5,4,0,0,0,0] [3,3,1,2,0,0,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N016plans <;> decide +kernel
def R020N017plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 3),(1, 4),(1, 5),(2, 3),(2, 7),(2, 8),(3, 4),(3, 5)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 4),(1, 3),(1, 5),(2, 3),(2, 7),(2, 8),(3, 4),(3, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 3),(1, 4),(1, 5),(2, 3),(2, 5),(2, 7),(3, 4),(3, 8)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 4),(1, 3),(1, 5),(2, 3),(2, 5),(2, 7),(3, 4),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 7),(3, 5),(3, 8)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 4),(1, 3),(1, 5),(2, 3),(2, 4),(2, 7),(3, 5),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 7),(3, 8)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 4),(1, 3),(1, 5),(2, 3),(2, 4),(2, 5),(3, 7),(3, 8)]⟩]
theorem R020N017 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [18,17,15,9,6,4,4,0,0,0,0] [3,3,1,1,0,1,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N017plans <;> decide +kernel
def R020N018plans : List Cert := [
]
theorem R020N018 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false]] 11 [19,16,14,8,6,5,5,0,0,0,0] [2,4,2,2,0,0,0,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N018plans <;> decide +kernel
def R020N019plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 5),(1, 7),(2, 3),(2, 4),(3, 4),(3, 5),(3, 8)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 5),(1, 7),(2, 3),(2, 4),(3, 4),(3, 5),(3, 8)]⟩]
theorem R020N019 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false]] 11 [19,16,14,9,6,5,4,0,0,0,0] [2,4,2,1,0,0,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N019plans <;> decide +kernel
end EFLQuadHallTree
