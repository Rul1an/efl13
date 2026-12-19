module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B157
public import EFL13.QuadHallTree.B158
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R015N224plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 3),(2, 5),(2, 8),(4, 6),(6, 9)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 3),(2, 5),(2, 8),(4, 6),(6, 9)]⟩]
theorem R015N224 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false]] 10 [31,20,19,16,10,9,8,0,0,0] [0,1,0,2,0,0,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N224plans <;> decide +kernel
def R015N225plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 3),(2, 5),(2, 6),(4, 8),(6, 9)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 3),(2, 5),(2, 6),(4, 8),(6, 9)]⟩]
theorem R015N225 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] 10 [31,20,19,17,10,8,8,0,0,0] [0,1,0,1,0,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N225plans <;> decide +kernel
def R015N226plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 3),(2, 4),(2, 8),(5, 6),(6, 9)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 3),(2, 4),(2, 8),(5, 6),(6, 9)]⟩]
theorem R015N226 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false]] 10 [31,21,18,16,10,9,8,0,0,0] [0,0,1,2,0,0,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N226plans <;> decide +kernel
def R015N227plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 3),(2, 4),(2, 6),(5, 8),(6, 9)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 3),(2, 4),(2, 6),(5, 8),(6, 9)]⟩]
theorem R015N227 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false]] 10 [31,21,18,17,10,8,8,0,0,0] [0,0,1,1,0,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N227plans <;> decide +kernel
def R015N228plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 3),(2, 4),(2, 5),(6, 8),(6, 9)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 3),(2, 4),(2, 5),(6, 8),(6, 9)]⟩]
theorem R015N228 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [31,21,19,16,10,8,8,0,0,0] [0,0,0,2,0,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N228plans <;> decide +kernel
theorem R015N214 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false]] 11 [18,15,10,9,8,5,4,4,0,0,0] [3,1,1,1,2,0,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,false,true,true,false,false,false],[false,false,true,false,false,true,true,false,false,false],[false,false,true,true,false,true,false,false,false,false],[false,true,false,false,false,true,true,false,false,false],[false,true,false,true,false,true,false,false,false,false],[false,true,true,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,false,true,false,true,false,false,false,false],[true,false,true,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R015N215,R015N216,R015N217,R015N218,R015N219,R015N220,R015N221,R015N222,R015N223,R015N224,R015N225,R015N226,R015N227,R015N228,True.intro⟩
def R015N229plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 6),(2, 7),(2, 8),(2, 9),(3, 5),(4, 6)],[],[(2, 7),(2, 8),(0, 2),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 6),(2, 9),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 6),(2, 7),(2, 8),(2, 9),(3, 4),(5, 6)],[],[(2, 7),(2, 8),(0, 2),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 6),(2, 9),(3, 4),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 6),(2, 5),(2, 7),(2, 8),(3, 6),(4, 9)],[],[(2, 7),(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 6),(2, 8),(3, 6),(4, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 6),(2, 5),(2, 7),(2, 8),(3, 4),(6, 9)],[],[(2, 7),(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 6),(2, 8),(3, 4),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 6),(2, 4),(2, 7),(2, 8),(3, 5),(6, 9)],[],[(2, 7),(2, 4),(0, 2),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 6),(2, 8),(3, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 6),(2, 3),(2, 7),(2, 8),(4, 9),(5, 6)],[],[(2, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 6),(2, 8),(4, 9),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 6),(2, 3),(2, 7),(2, 8),(4, 5),(6, 9)],[],[(2, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 6),(2, 8),(4, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 6),(2, 3),(2, 5),(2, 7),(4, 8),(6, 9)],[],[(2, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 6),(2, 5),(4, 8),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 6),(2, 3),(2, 4),(2, 7),(5, 8),(6, 9)],[],[(2, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 6),(2, 4),(5, 8),(6, 9)]⟩]
theorem R015N229 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false]] 11 [18,15,10,9,9,4,4,4,0,0,0] [3,1,1,1,1,1,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N229plans <;> decide +kernel
def R015N230plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 4),(1, 7),(2, 5),(2, 8),(2, 9),(3, 6),(5, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 4),(2, 5),(2, 8),(2, 9),(3, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 4),(1, 7),(2, 5),(2, 6),(2, 8),(3, 5),(6, 9)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 4),(2, 5),(2, 6),(2, 8),(3, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 4),(1, 7),(2, 3),(2, 5),(2, 8),(5, 6),(6, 9)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 4),(2, 3),(2, 5),(2, 8),(5, 6),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 4),(1, 7),(2, 3),(2, 5),(2, 6),(5, 8),(6, 9)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 4),(2, 3),(2, 5),(2, 6),(5, 8),(6, 9)]⟩]
theorem R015N230 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false]] 11 [18,15,11,8,8,5,4,4,0,0,0] [3,1,0,2,2,0,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N230plans <;> decide +kernel
end EFLQuadHallTree
