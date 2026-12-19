module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B126
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R014N102plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 5),(2, 4),(2, 8),(3, 9),(5, 6),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 4),(2, 8),(3, 9),(5, 6),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 5),(2, 4),(2, 8),(3, 6),(5, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 4),(2, 8),(3, 6),(5, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 5),(2, 4),(2, 8),(3, 5),(6, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 4),(2, 8),(3, 5),(6, 9),(6, 10)]⟩]
theorem R014N102 : EFLQuadHall.Node [[true,true,true,false,false,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false]] 10 [20,19,18,16,12,9,8,8,0,0] [1,0,1,2,0,0,1,1,0,0] [2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N102plans <;> decide +kernel
def R014N103plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 5),(2, 4),(2, 6),(3, 8),(5, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 4),(2, 6),(3, 8),(5, 9),(6, 10)]⟩]
theorem R014N103 : EFLQuadHall.Node [[true,true,true,false,false,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [20,19,18,17,12,8,8,8,0,0] [1,0,1,1,0,1,1,1,0,0] [2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N103plans <;> decide +kernel
def R014N104plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 5),(2, 4),(2, 5),(3, 8),(6, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 4),(2, 5),(3, 8),(6, 9),(6, 10)]⟩]
theorem R014N104 : EFLQuadHall.Node [[true,true,true,false,false,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [20,19,19,16,12,8,8,8,0,0] [1,0,0,2,0,1,1,1,0,0] [2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N104plans <;> decide +kernel
def R014N105plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 5),(2, 3),(2, 8),(4, 9),(5, 6),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 3),(2, 8),(4, 9),(5, 6),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 5),(2, 3),(2, 8),(4, 6),(5, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 3),(2, 8),(4, 6),(5, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 5),(2, 3),(2, 8),(4, 5),(6, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 3),(2, 8),(4, 5),(6, 9),(6, 10)]⟩]
theorem R014N105 : EFLQuadHall.Node [[true,true,true,false,false,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false]] 10 [21,18,18,16,12,9,8,8,0,0] [0,1,1,2,0,0,1,1,0,0] [2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N105plans <;> decide +kernel
def R014N106plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(4, 8),(5, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(4, 8),(5, 9),(6, 10)]⟩]
theorem R014N106 : EFLQuadHall.Node [[true,true,true,false,false,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [21,18,18,17,12,8,8,8,0,0] [0,1,1,1,0,1,1,1,0,0] [2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N106plans <;> decide +kernel
def R014N107plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 5),(2, 3),(2, 4),(5, 8),(6, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 3),(2, 4),(5, 8),(6, 9),(6, 10)]⟩]
theorem R014N107 : EFLQuadHall.Node [[true,true,true,false,false,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [21,19,18,16,12,8,8,8,0,0] [0,0,1,2,0,1,1,1,0,0] [2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N107plans <;> decide +kernel
theorem R014N099 : EFLQuadHall.Node [[true,true,true,false,false,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [19,10,9,9,8,6,4,4,4,0,0] [2,1,1,1,2,0,1,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,true,false,false,false],[false,false,false,true,false,true,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R014N100,R014N101,R014N102,R014N103,R014N104,R014N105,R014N106,R014N107,True.intro⟩
def R014N108plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 3),(1, 8),(2, 9),(2, 10),(4, 5),(4, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 9),(2, 10),(4, 5),(4, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 3),(1, 8),(2, 4),(2, 9),(4, 5),(5, 6),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 4),(2, 9),(4, 5),(5, 6),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 3),(1, 8),(2, 4),(2, 5),(4, 9),(5, 6),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 4),(2, 5),(4, 9),(5, 6),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 3),(1, 8),(2, 4),(2, 5),(4, 6),(5, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 4),(2, 5),(4, 6),(5, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 3),(1, 8),(2, 4),(2, 5),(4, 5),(6, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 4),(2, 5),(4, 5),(6, 9),(6, 10)]⟩]
theorem R014N108 : EFLQuadHall.Node [[true,true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false]] 11 [19,11,8,8,8,6,5,4,4,0,0] [2,0,2,2,2,0,0,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N108plans <;> decide +kernel
end EFLQuadHallTree
