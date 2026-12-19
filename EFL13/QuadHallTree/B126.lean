module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B125
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R014N094plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 8),(2, 4),(2, 9),(3, 5),(5, 6),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 8),(2, 4),(2, 9),(3, 5),(5, 6),(6, 10)]⟩]
theorem R014N094 : EFLQuadHall.Node [[true,true,true,false,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,true,false,false,false,false],[false,true,false,false,false,false,true,false,false,false]] 10 [20,19,16,16,12,10,9,8,0,0] [1,0,2,2,0,0,0,1,0,0] [2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N094plans <;> decide +kernel
def R014N095plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 8),(2, 4),(2, 5),(3, 9),(5, 6),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 8),(2, 4),(2, 5),(3, 9),(5, 6),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 8),(2, 4),(2, 5),(3, 6),(5, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 8),(2, 4),(2, 5),(3, 6),(5, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 8),(2, 4),(2, 5),(3, 5),(6, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 8),(2, 4),(2, 5),(3, 5),(6, 9),(6, 10)]⟩]
theorem R014N095 : EFLQuadHall.Node [[true,true,true,false,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,true,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [20,19,17,16,12,10,8,8,0,0] [1,0,1,2,0,0,1,1,0,0] [2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N095plans <;> decide +kernel
def R014N096plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 8),(2, 3),(2, 9),(4, 5),(5, 6),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 8),(2, 3),(2, 9),(4, 5),(5, 6),(6, 10)]⟩]
theorem R014N096 : EFLQuadHall.Node [[true,true,true,false,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,true,false,false,false,false],[true,false,false,false,false,false,true,false,false,false]] 10 [21,18,16,16,12,10,9,8,0,0] [0,1,2,2,0,0,0,1,0,0] [2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N096plans <;> decide +kernel
def R014N097plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 8),(2, 3),(2, 5),(4, 9),(5, 6),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 8),(2, 3),(2, 5),(4, 9),(5, 6),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 8),(2, 3),(2, 5),(4, 6),(5, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 8),(2, 3),(2, 5),(4, 6),(5, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 8),(2, 3),(2, 5),(4, 5),(6, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 8),(2, 3),(2, 5),(4, 5),(6, 9),(6, 10)]⟩]
theorem R014N097 : EFLQuadHall.Node [[true,true,true,false,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,true,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [21,18,17,16,12,10,8,8,0,0] [0,1,1,2,0,0,1,1,0,0] [2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N097plans <;> decide +kernel
def R014N098plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 8),(2, 3),(2, 4),(5, 6),(5, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 8),(2, 3),(2, 4),(5, 6),(5, 9),(6, 10)]⟩]
theorem R014N098 : EFLQuadHall.Node [[true,true,true,false,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,true,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [21,19,16,16,12,10,8,8,0,0] [0,0,2,2,0,0,1,1,0,0] [2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N098plans <;> decide +kernel
theorem R014N090 : EFLQuadHall.Node [[true,true,true,false,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,true,false,false,false,false]] 11 [19,10,9,8,8,6,5,4,4,0,0] [2,1,1,2,2,0,0,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,true,false,false],[false,false,true,false,false,false,true,false,false,false],[false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,false,true,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,true,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R014N091,R014N092,R014N093,R014N094,R014N095,R014N096,R014N097,R014N098,True.intro⟩
def R014N100plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 5),(2, 8),(2, 9),(3, 10),(4, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 8),(2, 9),(3, 10),(4, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 5),(2, 8),(2, 9),(3, 6),(4, 10),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 8),(2, 9),(3, 6),(4, 10),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 5),(2, 8),(2, 9),(3, 6),(4, 6),(5, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 8),(2, 9),(3, 6),(4, 6),(5, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 5),(2, 8),(2, 9),(3, 6),(4, 5),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 8),(2, 9),(3, 6),(4, 5),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 5),(2, 8),(2, 9),(3, 4),(5, 6),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 8),(2, 9),(3, 4),(5, 6),(6, 10)]⟩]
theorem R014N100 : EFLQuadHall.Node [[true,true,true,false,false,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,false,true,true,false,false,false]] 10 [20,18,18,16,12,9,9,8,0,0] [1,1,1,2,0,0,0,1,0,0] [2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N100plans <;> decide +kernel
def R014N101plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 5),(2, 6),(2, 8),(3, 9),(4, 10),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 6),(2, 8),(3, 9),(4, 10),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 5),(2, 6),(2, 8),(3, 9),(4, 6),(5, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 6),(2, 8),(3, 9),(4, 6),(5, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 5),(2, 6),(2, 8),(3, 9),(4, 5),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 6),(2, 8),(3, 9),(4, 5),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 5),(2, 6),(2, 8),(3, 6),(4, 9),(5, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 6),(2, 8),(3, 6),(4, 9),(5, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 7),(1, 2),(1, 4),(1, 5),(2, 6),(2, 8),(3, 4),(5, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 6),(2, 8),(3, 4),(5, 9),(6, 10)]⟩]
theorem R014N101 : EFLQuadHall.Node [[true,true,true,false,false,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,false,false,true,false,true,false,false,false,false]] 10 [20,18,18,17,12,9,8,8,0,0] [1,1,1,1,0,0,1,1,0,0] [2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N101plans <;> decide +kernel
end EFLQuadHallTree
