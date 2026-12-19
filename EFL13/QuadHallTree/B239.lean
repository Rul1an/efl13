module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R062N024plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 3),(1, 6),(1, 8),(2, 4),(2, 6),(5, 9)],[],[(1, 8),(1, 3),(1, 6),(0, 1),(0, 3),(0, 2),(0, 4),(0, 5),(0, 7),(2, 4),(2, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 3),(1, 6),(1, 8),(2, 4),(2, 5),(6, 9)],[],[(1, 8),(1, 3),(1, 6),(0, 1),(0, 3),(0, 2),(0, 4),(0, 5),(0, 7),(2, 4),(2, 5),(6, 9)]⟩]
theorem R062N024 : EFLQuadHall.Node [[true,true,true,true,true,false,true,false,false,false,false,false],[false,true,false,false,true,false,true,false,false,false,false]] 11 [14,11,10,10,9,6,5,4,0,0,0] [2,0,1,1,1,0,0,1,0,0,0] [3,2,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R062N024plans <;> decide +kernel
def R062N025plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 3),(1, 4),(1, 8),(2, 5),(2, 6),(6, 9)],[],[(1, 8),(1, 3),(1, 4),(0, 1),(0, 3),(0, 2),(0, 4),(0, 5),(0, 7),(2, 5),(2, 6),(6, 9)]⟩]
theorem R062N025 : EFLQuadHall.Node [[true,true,true,true,true,false,true,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false]] 11 [14,11,11,10,8,6,5,4,0,0,0] [2,0,0,1,2,0,0,1,0,0,0] [3,2,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R062N025plans <;> decide +kernel
def R062N026plans : List Cert := [
]
theorem R062N026 : EFLQuadHall.Node [[true,true,true,true,true,false,true,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false]] 11 [14,11,11,10,9,6,4,4,0,0,0] [2,0,0,1,1,0,1,1,0,0,0] [3,2,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R062N026plans <;> decide +kernel
def R062N027plans : List Cert := [
]
theorem R062N027 : EFLQuadHall.Node [[true,true,true,true,true,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [14,11,11,11,8,6,4,4,0,0,0] [2,0,0,0,2,0,1,1,0,0,0] [3,2,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R062N027plans <;> decide +kernel
def R062N028plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 8),(1, 9),(2, 6),(3, 6),(4, 5)],[],[(1, 8),(1, 2),(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(2, 6),(3, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 8),(1, 9),(2, 6),(3, 4),(5, 6)],[],[(1, 8),(1, 2),(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(2, 6),(3, 4),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 8),(1, 9),(2, 3),(4, 6),(5, 6)],[],[(1, 8),(1, 2),(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(2, 3),(4, 6),(5, 6)]⟩]
theorem R062N028 : EFLQuadHall.Node [[true,true,true,true,true,false,true,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false]] 11 [15,10,10,10,8,6,5,5,0,0,0] [1,1,1,1,2,0,0,0,0,0,0] [3,2,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R062N028plans <;> decide +kernel
def R062N029plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 6),(1, 8),(2, 6),(3, 9),(4, 5)],[],[(1, 8),(1, 2),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(2, 6),(3, 9),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 6),(1, 8),(2, 6),(3, 4),(5, 9)],[],[(1, 8),(1, 2),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(2, 6),(3, 4),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 6),(1, 8),(2, 3),(4, 9),(5, 6)],[],[(1, 8),(1, 2),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(2, 3),(4, 9),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 6),(1, 8),(2, 3),(4, 6),(5, 9)],[],[(1, 8),(1, 2),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(2, 3),(4, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 6),(1, 8),(2, 3),(4, 5),(6, 9)],[],[(1, 8),(1, 2),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(2, 3),(4, 5),(6, 9)]⟩]
theorem R062N029 : EFLQuadHall.Node [[true,true,true,true,true,false,true,false,false,false,false,false],[true,false,false,false,true,false,true,false,false,false,false]] 11 [15,10,10,10,9,6,5,4,0,0,0] [1,1,1,1,1,0,0,1,0,0,0] [3,2,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R062N029plans <;> decide +kernel
def R062N030plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 8),(2, 6),(4, 9),(5, 6)],[],[(1, 8),(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(2, 6),(4, 9),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 8),(2, 6),(4, 6),(5, 9)],[],[(1, 8),(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(2, 6),(4, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 8),(2, 6),(4, 5),(6, 9)],[],[(1, 8),(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(2, 6),(4, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 8),(2, 4),(5, 6),(6, 9)],[],[(1, 8),(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(2, 4),(5, 6),(6, 9)]⟩]
theorem R062N030 : EFLQuadHall.Node [[true,true,true,true,true,false,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false]] 11 [15,11,10,10,8,6,5,4,0,0,0] [1,0,1,1,2,0,0,1,0,0,0] [3,2,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R062N030plans <;> decide +kernel
def R062N031plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 6),(2, 6),(4, 8),(5, 9)],[],[(2, 6),(1, 2),(0, 2),(0, 7),(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(4, 8),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 6),(2, 4),(5, 8),(6, 9)],[],[(2, 4),(1, 2),(0, 2),(0, 4),(0, 1),(0, 3),(0, 5),(0, 7),(1, 3),(1, 6),(5, 8),(6, 9)]⟩]
theorem R062N031 : EFLQuadHall.Node [[true,true,true,true,true,false,true,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false]] 11 [15,11,10,10,9,6,4,4,0,0,0] [1,0,1,1,1,0,1,1,0,0,0] [3,2,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R062N031plans <;> decide +kernel
end EFLQuadHallTree
