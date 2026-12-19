module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B063
public import EFL13.QuadHallTree.B076
public import EFL13.QuadHallTree.B087
public import EFL13.QuadHallTree.B089
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R010N224plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 5),(3, 8),(4, 9),(6, 7),(7, 10)],[],[(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 8),(4, 9),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 5),(3, 8),(4, 7),(6, 9),(7, 10)],[],[(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 8),(4, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 5),(3, 8),(4, 6),(7, 9),(7, 10)],[],[(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 8),(4, 6),(7, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 5),(3, 7),(4, 8),(6, 9),(7, 10)],[],[(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 8),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 5),(3, 6),(4, 8),(7, 9),(7, 10)],[],[(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 6),(4, 8),(7, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 5),(3, 4),(6, 8),(7, 9),(7, 10)],[],[(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(6, 8),(7, 9),(7, 10)]⟩]
theorem R010N224 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,true,false,false,false,false,false,false,false]] 10 [20,20,19,18,16,8,8,8,0,0] [1,1,0,1,2,1,1,1,0,0] [2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N224plans <;> decide +kernel
def R010N225plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 3),(4, 8),(5, 9),(6, 7),(7, 10)],[],[(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(4, 8),(5, 9),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 3),(4, 8),(5, 7),(6, 9),(7, 10)],[],[(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(4, 8),(5, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 3),(4, 8),(5, 6),(7, 9),(7, 10)],[],[(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(4, 8),(5, 6),(7, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 3),(4, 7),(5, 8),(6, 9),(7, 10)],[],[(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(4, 7),(5, 8),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 3),(4, 5),(6, 8),(7, 9),(7, 10)],[],[(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(4, 5),(6, 8),(7, 9),(7, 10)]⟩]
theorem R010N225 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false]] 10 [21,20,18,18,16,8,8,8,0,0] [0,1,1,1,2,1,1,1,0,0] [2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N225plans <;> decide +kernel
theorem R010N222 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [15,10,10,9,9,8,4,4,4,0,0] [1,1,1,1,1,2,1,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R010N223,R010N224,R010N225,True.intro⟩
def R010N226plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 8),(2, 5),(4, 9),(5, 6),(6, 7),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 5),(4, 9),(5, 6),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 8),(2, 5),(4, 6),(5, 9),(6, 7),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 5),(4, 6),(5, 9),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 8),(2, 5),(4, 6),(5, 7),(6, 9),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 5),(4, 6),(5, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 8),(2, 5),(4, 6),(5, 6),(7, 9),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 5),(4, 6),(5, 6),(7, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 8),(2, 5),(4, 5),(6, 7),(6, 9),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 5),(4, 5),(6, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 8),(2, 4),(5, 6),(5, 9),(6, 7),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 4),(5, 6),(5, 9),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 8),(2, 4),(5, 6),(5, 7),(6, 9),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 4),(5, 6),(5, 7),(6, 9),(7, 10)]⟩]
theorem R010N226 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false]] 11 [15,11,10,8,8,8,5,4,4,0,0] [1,0,1,2,2,2,0,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N226plans <;> decide +kernel
def R010N227plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(4, 8),(5, 9),(6, 7),(7, 10)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(4, 8),(5, 9),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(4, 8),(5, 7),(6, 9),(7, 10)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(4, 8),(5, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(4, 8),(5, 6),(7, 9),(7, 10)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(4, 8),(5, 6),(7, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(4, 7),(5, 8),(6, 9),(7, 10)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(4, 7),(5, 8),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(4, 6),(5, 8),(7, 9),(7, 10)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 8),(7, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(4, 5),(6, 8),(7, 9),(7, 10)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(4, 5),(6, 8),(7, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 5),(4, 8),(6, 7),(6, 9),(7, 10)],[],[(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(4, 8),(6, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 5),(4, 6),(6, 8),(7, 9),(7, 10)],[],[(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(6, 8),(7, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 4),(5, 8),(6, 7),(6, 9),(7, 10)],[],[(2, 4),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(5, 8),(6, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 4),(5, 6),(6, 8),(7, 9),(7, 10)],[],[(2, 4),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(5, 6),(6, 8),(7, 9),(7, 10)]⟩]
theorem R010N227 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [15,11,10,9,8,8,4,4,4,0,0] [1,0,1,1,2,2,1,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N227plans <;> decide +kernel
def R010N228plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(2, 5),(5, 8),(6, 7),(6, 9),(7, 10)],[],[(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 4),(5, 8),(6, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(2, 5),(5, 6),(6, 8),(7, 9),(7, 10)],[],[(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 4),(5, 6),(6, 8),(7, 9),(7, 10)]⟩]
theorem R010N228 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [15,11,11,8,8,8,4,4,4,0,0] [1,0,0,2,2,2,1,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N228plans <;> decide +kernel
theorem R010N192 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false]] 12 [9,7,5,5,4,4,4,2,2,2,0,0] [3,2,1,1,2,2,2,1,1,1,0,0] [4,3,2,2,2,2,2,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,true,true,false,false],[false,false,false,true,false,false,true,true,false,false,false],[false,false,false,true,true,false,true,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,true,false,false,false,false,true,true,false,false,false],[false,true,false,true,false,false,true,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false],[true,false,false,true,false,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R010N193,R010N194,R010N200,R010N206,R010N207,R010N208,R010N209,R010N210,R010N211,R010N212,R010N213,R010N222,R010N226,R010N227,R010N228,True.intro⟩
theorem R010N000 : EFLQuadHall.Node [] 13 [4,4,3,2,2,2,2,2,1,1,1,0,0] [4,4,3,2,2,2,2,2,1,1,1,0,0] [4,4,3,2,2,2,2,2,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,true,false,false,false,false,true,true,true,false,false],[false,false,true,true,false,false,false,true,true,false,false,false],[false,false,true,true,true,false,false,true,false,false,false,false],[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,false,false,true,true,true,false,false],[false,true,true,false,false,false,false,true,true,false,false,false],[false,true,true,true,false,false,false,true,false,false,false,false],[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,true,true,true,false,false],[true,false,true,false,false,false,false,true,true,false,false,false],[true,false,true,true,false,false,false,true,false,false,false,false],[true,false,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,true,true,false,false,false],[true,true,true,false,false,false,false,true,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R010N001,R010N002,R010N014,R010N031,R010N047,R010N048,R010N060,R010N080,R010N103,R010N104,R010N118,R010N143,R010N163,R010N168,R010N192,True.intro⟩
end EFLQuadHallTree
