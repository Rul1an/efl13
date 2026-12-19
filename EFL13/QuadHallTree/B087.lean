module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B086
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R010N194 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,true,true,false,false,false]] 11 [14,10,10,9,8,8,5,5,4,0,0] [2,1,1,1,2,2,0,0,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R010N195,R010N196,R010N197,R010N198,R010N199,True.intro⟩
def R010N201plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 8),(2, 5),(2, 7),(3, 9),(4, 10),(6, 7)],[],[(1, 8),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 5),(2, 7),(3, 9),(4, 10),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 8),(2, 5),(2, 7),(3, 9),(4, 7),(6, 10)],[],[(1, 8),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 5),(2, 7),(3, 9),(4, 7),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 8),(2, 5),(2, 7),(3, 9),(4, 6),(7, 10)],[],[(1, 8),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 5),(2, 7),(3, 9),(4, 6),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 8),(2, 5),(2, 7),(3, 7),(4, 9),(6, 10)],[],[(1, 8),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 5),(2, 7),(3, 7),(4, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 8),(2, 5),(2, 7),(3, 6),(4, 9),(7, 10)],[],[(1, 8),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 5),(2, 7),(3, 6),(4, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 8),(2, 5),(2, 7),(3, 4),(6, 9),(7, 10)],[],[(1, 8),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 5),(2, 7),(3, 4),(6, 9),(7, 10)]⟩]
theorem R010N201 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,true,false,false,false,false],[false,false,true,false,true,false,false,false,false,false]] 10 [20,20,19,18,17,10,8,8,0,0] [1,1,0,1,1,0,1,1,0,0] [2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N201plans <;> decide +kernel
def R010N202plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 8),(2, 5),(2, 6),(3, 9),(4, 7),(7, 10)],[],[(1, 8),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 5),(2, 6),(3, 9),(4, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 8),(2, 5),(2, 6),(3, 7),(4, 9),(7, 10)],[],[(1, 8),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 5),(2, 6),(3, 7),(4, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 8),(2, 5),(2, 6),(3, 4),(7, 9),(7, 10)],[],[(1, 8),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 5),(2, 6),(3, 4),(7, 9),(7, 10)]⟩]
theorem R010N202 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [20,20,19,19,16,10,8,8,0,0] [1,1,0,0,2,0,1,1,0,0] [2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N202plans <;> decide +kernel
def R010N203plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 8),(2, 3),(2, 7),(4, 9),(5, 10),(6, 7)],[],[(1, 8),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 9),(5, 10),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 8),(2, 3),(2, 7),(4, 9),(5, 7),(6, 10)],[],[(1, 8),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 9),(5, 7),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 8),(2, 3),(2, 7),(4, 9),(5, 6),(7, 10)],[],[(1, 8),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 9),(5, 6),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 8),(2, 3),(2, 7),(4, 7),(5, 9),(6, 10)],[],[(1, 8),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 7),(5, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 8),(2, 3),(2, 7),(4, 5),(6, 9),(7, 10)],[],[(1, 8),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 5),(6, 9),(7, 10)]⟩]
theorem R010N203 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,true,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [21,20,18,18,17,10,8,8,0,0] [0,1,1,1,1,0,1,1,0,0] [2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N203plans <;> decide +kernel
def R010N204plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 8),(2, 3),(2, 5),(4, 9),(6, 7),(7, 10)],[],[(1, 8),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 5),(4, 9),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 8),(2, 3),(2, 5),(4, 7),(6, 9),(7, 10)],[],[(1, 8),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 5),(4, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 8),(2, 3),(2, 5),(4, 6),(7, 9),(7, 10)],[],[(1, 8),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 5),(4, 6),(7, 9),(7, 10)]⟩]
theorem R010N204 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,true,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [21,20,19,18,16,10,8,8,0,0] [0,1,0,1,2,0,1,1,0,0] [2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N204plans <;> decide +kernel
def R010N205plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 8),(2, 3),(2, 4),(5, 9),(6, 7),(7, 10)],[],[(1, 8),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 4),(5, 9),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 8),(2, 3),(2, 4),(5, 7),(6, 9),(7, 10)],[],[(1, 8),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 4),(5, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 8),(2, 3),(2, 4),(5, 6),(7, 9),(7, 10)],[],[(1, 8),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 4),(5, 6),(7, 9),(7, 10)]⟩]
theorem R010N205 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,true,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [21,21,18,18,16,10,8,8,0,0] [0,0,1,1,2,0,1,1,0,0] [2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N205plans <;> decide +kernel
theorem R010N200 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,true,false,false,false,false]] 11 [14,10,10,9,9,8,5,4,4,0,0] [2,1,1,1,1,2,0,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R010N201,R010N202,R010N203,R010N204,R010N205,True.intro⟩
def R010N206plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(2, 6),(3, 8),(4, 9),(7, 10)],[],[(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 5),(1, 6),(1, 7),(2, 6),(3, 8),(4, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(2, 5),(4, 8),(6, 9),(7, 10)],[],[(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(4, 8),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(2, 4),(5, 8),(6, 9),(7, 10)],[],[(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 5),(1, 6),(1, 7),(2, 4),(5, 8),(6, 9),(7, 10)]⟩]
theorem R010N206 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false]] 11 [14,10,10,9,9,9,4,4,4,0,0] [2,1,1,1,1,1,1,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N206plans <;> decide +kernel
end EFLQuadHallTree
