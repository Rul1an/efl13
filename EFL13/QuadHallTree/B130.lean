module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B129
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R014N126plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 7),(2, 3),(2, 6),(4, 8),(5, 9),(6, 10)],[],[(1, 7),(1, 5),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 6),(4, 8),(5, 9),(6, 10)]⟩]
theorem R014N126 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [21,20,18,17,10,8,8,8,0,0] [0,1,1,1,0,1,1,1,0,0] [2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N126plans <;> decide +kernel
def R014N127plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 7),(2, 3),(2, 5),(4, 8),(6, 9),(6, 10)],[],[(1, 7),(1, 5),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 5),(4, 8),(6, 9),(6, 10)]⟩]
theorem R014N127 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [21,20,19,16,10,8,8,8,0,0] [0,1,0,2,0,1,1,1,0,0] [2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N127plans <;> decide +kernel
def R014N128plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 7),(2, 3),(2, 4),(5, 8),(6, 9),(6, 10)],[],[(1, 7),(1, 5),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 4),(5, 8),(6, 9),(6, 10)]⟩]
theorem R014N128 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [21,21,18,16,10,8,8,8,0,0] [0,0,1,2,0,1,1,1,0,0] [2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N128plans <;> decide +kernel
theorem R014N120 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false]] 11 [19,10,10,9,8,5,4,4,4,0,0] [2,1,1,1,2,0,1,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,true,false,false,false],[false,false,false,true,false,true,false,false,false,false],[false,false,true,false,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R014N121,R014N122,R014N123,R014N124,R014N125,R014N126,R014N127,R014N128,True.intro⟩
def R014N129plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 7),(2, 8),(3, 9),(4, 10),(5, 6)],[],[(2, 7),(2, 8),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 9),(4, 10),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 7),(2, 8),(3, 9),(4, 5),(6, 10)],[],[(2, 7),(2, 8),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 9),(4, 5),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 7),(2, 8),(3, 5),(4, 9),(6, 10)],[],[(2, 7),(2, 8),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 7),(2, 8),(3, 4),(5, 9),(6, 10)],[],[(2, 7),(2, 8),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 5),(2, 7),(3, 8),(4, 9),(6, 10)],[],[(2, 7),(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 8),(4, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 3),(2, 7),(4, 8),(5, 9),(6, 10)],[],[(2, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(4, 8),(5, 9),(6, 10)]⟩]
theorem R014N129 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [19,10,10,9,9,4,4,4,4,0,0] [2,1,1,1,1,1,1,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N129plans <;> decide +kernel
def R014N130plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 7),(2, 8),(2, 9),(4, 5),(5, 6),(6, 10)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 8),(2, 9),(4, 5),(5, 6),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 7),(2, 5),(2, 8),(4, 9),(5, 6),(6, 10)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 5),(2, 8),(4, 9),(5, 6),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 7),(2, 5),(2, 8),(4, 6),(5, 9),(6, 10)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 5),(2, 8),(4, 6),(5, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 7),(2, 5),(2, 8),(4, 5),(6, 9),(6, 10)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 5),(2, 8),(4, 5),(6, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 7),(2, 5),(2, 6),(4, 8),(5, 9),(6, 10)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 5),(2, 6),(4, 8),(5, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 7),(2, 4),(2, 8),(5, 6),(5, 9),(6, 10)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 4),(2, 8),(5, 6),(5, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 7),(2, 4),(2, 5),(5, 8),(6, 9),(6, 10)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 4),(2, 5),(5, 8),(6, 9),(6, 10)]⟩]
theorem R014N130 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false]] 11 [19,11,10,8,8,5,4,4,4,0,0] [2,0,1,2,2,0,1,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N130plans <;> decide +kernel
def R014N131plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 7),(2, 8),(4, 9),(5, 6),(6, 10)],[],[(2, 7),(2, 8),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(4, 9),(5, 6),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 7),(2, 8),(4, 6),(5, 9),(6, 10)],[],[(2, 7),(2, 8),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 7),(2, 8),(4, 5),(6, 9),(6, 10)],[],[(2, 7),(2, 8),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(4, 5),(6, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(2, 7),(4, 8),(5, 9),(6, 10)],[],[(2, 7),(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(4, 8),(5, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 5),(2, 7),(4, 8),(6, 9),(6, 10)],[],[(2, 7),(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(4, 8),(6, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 4),(2, 7),(5, 8),(6, 9),(6, 10)],[],[(2, 7),(2, 4),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(5, 8),(6, 9),(6, 10)]⟩]
theorem R014N131 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [19,11,10,9,8,4,4,4,4,0,0] [2,0,1,1,2,1,1,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N131plans <;> decide +kernel
def R014N132plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(2, 7),(2, 8),(5, 6),(5, 9),(6, 10)],[],[(2, 7),(2, 8),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 4),(5, 6),(5, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(2, 5),(2, 7),(5, 8),(6, 9),(6, 10)],[],[(2, 7),(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 4),(5, 8),(6, 9),(6, 10)]⟩]
theorem R014N132 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,11,11,8,8,4,4,4,4,0,0] [2,0,0,2,2,1,1,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N132plans <;> decide +kernel
end EFLQuadHallTree
