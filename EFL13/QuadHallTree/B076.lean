module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B075
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R010N112plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(2, 4),(2, 6),(3, 10),(5, 7),(6, 7)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 4),(1, 5),(2, 4),(2, 6),(3, 10),(5, 7),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(2, 4),(2, 6),(3, 7),(5, 10),(6, 7)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 4),(1, 5),(2, 4),(2, 6),(3, 7),(5, 10),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(2, 4),(2, 6),(3, 7),(5, 7),(6, 10)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 4),(1, 5),(2, 4),(2, 6),(3, 7),(5, 7),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(2, 4),(2, 6),(3, 7),(5, 6),(7, 10)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 4),(1, 5),(2, 4),(2, 6),(3, 7),(5, 6),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(2, 4),(2, 6),(3, 6),(5, 7),(7, 10)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 4),(1, 5),(2, 4),(2, 6),(3, 6),(5, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(2, 4),(2, 6),(3, 5),(6, 7),(7, 10)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 4),(1, 5),(2, 4),(2, 6),(3, 5),(6, 7),(7, 10)]⟩]
theorem R010N112 : EFLQuadHall.Node [[true,false,true,false,false,false,false,true,true,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [20,19,18,17,16,12,12,8,0,0] [1,0,1,1,2,0,0,1,0,0] [2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N112plans <;> decide +kernel
def R010N113plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(2, 4),(2, 5),(3, 6),(6, 7),(7, 10)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 4),(1, 5),(2, 4),(2, 5),(3, 6),(6, 7),(7, 10)]⟩]
theorem R010N113 : EFLQuadHall.Node [[true,false,true,false,false,false,false,true,true,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [20,19,19,16,16,12,12,8,0,0] [1,0,0,2,2,0,0,1,0,0] [2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N113plans <;> decide +kernel
def R010N114plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(4, 10),(5, 7),(6, 7)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(4, 10),(5, 7),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(4, 7),(5, 10),(6, 7)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(4, 7),(5, 10),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(4, 7),(5, 7),(6, 10)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(4, 7),(5, 7),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(4, 7),(5, 6),(7, 10)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(4, 7),(5, 6),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(4, 6),(5, 7),(7, 10)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(4, 6),(5, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(4, 5),(6, 7),(7, 10)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(4, 5),(6, 7),(7, 10)]⟩]
theorem R010N114 : EFLQuadHall.Node [[true,false,true,false,false,false,false,true,true,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [21,18,18,17,16,12,12,8,0,0] [0,1,1,1,2,0,0,1,0,0] [2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N114plans <;> decide +kernel
def R010N115plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(2, 3),(2, 4),(5, 6),(6, 7),(7, 10)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 4),(1, 5),(2, 3),(2, 4),(5, 6),(6, 7),(7, 10)]⟩]
theorem R010N115 : EFLQuadHall.Node [[true,false,true,false,false,false,false,true,true,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [21,19,18,16,16,12,12,8,0,0] [0,0,1,2,2,0,0,1,0,0] [2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N115plans <;> decide +kernel
theorem R010N110 : EFLQuadHall.Node [[true,false,true,false,false,false,false,true,true,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [13,10,9,9,8,8,6,6,4,0,0] [2,1,1,1,2,2,0,0,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R010N111,R010N112,R010N113,R010N114,R010N115,True.intro⟩
def R010N116plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 3),(1, 10),(2, 4),(2, 5),(4, 6),(5, 7),(6, 7)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 3),(1, 10),(2, 4),(2, 5),(4, 6),(5, 7),(6, 7)]⟩]
theorem R010N116 : EFLQuadHall.Node [[true,false,true,false,false,false,false,true,true,false,false,false],[true,true,false,false,false,false,false,false,true,false,false]] 11 [13,11,8,8,8,8,6,6,5,0,0] [2,0,2,2,2,2,0,0,0,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N116plans <;> decide +kernel
def R010N117plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(4, 10),(5, 7),(6, 7)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(4, 10),(5, 7),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(4, 7),(5, 10),(6, 7)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(4, 7),(5, 10),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(4, 7),(5, 7),(6, 10)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(4, 7),(5, 7),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(4, 7),(5, 6),(7, 10)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(4, 7),(5, 6),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(4, 5),(6, 7),(7, 10)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(4, 5),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 8),(0, 9),(1, 2),(1, 3),(1, 4),(2, 4),(2, 5),(5, 6),(6, 7),(7, 10)],[],[(0, 8),(0, 3),(0, 1),(0, 9),(1, 2),(1, 3),(1, 4),(2, 4),(2, 5),(5, 6),(6, 7),(7, 10)]⟩]
theorem R010N117 : EFLQuadHall.Node [[true,false,true,false,false,false,false,true,true,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [13,11,9,8,8,8,6,6,4,0,0] [2,0,1,2,2,2,0,0,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N117plans <;> decide +kernel
theorem R010N104 : EFLQuadHall.Node [[true,false,true,false,false,false,false,true,true,false,false,false]] 12 [9,6,5,4,4,4,4,3,3,2,0,0] [3,3,1,2,2,2,2,0,0,1,0,0] [4,3,2,2,2,2,2,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,true,true,false,false,false,false,true,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,true,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,true,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,true,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R010N105,R010N106,R010N107,R010N108,R010N109,R010N110,R010N116,R010N117,True.intro⟩
end EFLQuadHallTree
