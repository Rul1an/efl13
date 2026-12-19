module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B159
public import EFL13.QuadHallTree.B161
public import EFL13.QuadHallTree.B162
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R015N256plans : List Cert := [
]
theorem R015N256 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [30,21,19,16,8,8,8,0,0,0] [1,0,0,2,1,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N256plans <;> decide +kernel
def R015N257plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 3),(2, 7),(4, 8),(5, 6),(6, 9)],[],[(2, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(4, 8),(5, 6),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 3),(2, 7),(4, 6),(5, 8),(6, 9)],[],[(2, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 8),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 3),(2, 7),(4, 5),(6, 8),(6, 9)],[],[(2, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(4, 5),(6, 8),(6, 9)]⟩]
theorem R015N257 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [31,20,18,16,9,8,8,0,0,0] [0,1,1,2,0,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N257plans <;> decide +kernel
def R015N258plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 3),(2, 6),(4, 7),(5, 8),(6, 9)],[],[(4, 7),(0, 4),(0, 3),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 6),(5, 8),(6, 9)]⟩]
theorem R015N258 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [31,20,18,17,8,8,8,0,0,0] [0,1,1,1,1,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N258plans <;> decide +kernel
def R015N259plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 3),(2, 5),(4, 7),(6, 8),(6, 9)],[],[(4, 7),(0, 4),(0, 3),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 5),(6, 8),(6, 9)]⟩]
theorem R015N259 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [31,20,19,16,8,8,8,0,0,0] [0,1,0,2,1,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N259plans <;> decide +kernel
def R015N260plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(5, 7),(6, 8),(6, 9)],[],[(5, 7),(1, 5),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 4),(6, 8),(6, 9)]⟩]
theorem R015N260 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [31,21,18,16,8,8,8,0,0,0] [0,0,1,2,1,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N260plans <;> decide +kernel
theorem R015N249 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [19,15,10,9,8,4,4,4,0,0,0] [2,1,1,1,2,1,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R015N250,R015N251,R015N252,R015N253,R015N254,R015N255,R015N256,R015N257,R015N258,R015N259,R015N260,True.intro⟩
def R015N261plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(2, 7),(2, 8),(3, 5),(5, 6),(6, 9)],[],[(2, 7),(2, 8),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 4),(3, 5),(5, 6),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(2, 5),(2, 7),(3, 6),(5, 8),(6, 9)],[],[(2, 7),(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 4),(3, 6),(5, 8),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(2, 5),(2, 7),(3, 5),(6, 8),(6, 9)],[],[(2, 7),(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 4),(3, 5),(6, 8),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(2, 3),(2, 7),(5, 6),(5, 8),(6, 9)],[],[(2, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 4),(5, 6),(5, 8),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(5, 7),(6, 8),(6, 9)],[],[(5, 7),(2, 5),(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 4),(6, 8),(6, 9)]⟩]
theorem R015N261 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,15,11,8,8,4,4,4,0,0,0] [2,1,0,2,2,1,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N261plans <;> decide +kernel
theorem R015N206 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false]] 12 [9,9,7,5,4,4,2,2,2,0,0,0] [3,3,2,1,2,2,1,1,1,0,0,0] [4,4,3,2,2,2,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,true,false,true,true,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R015N207,R015N208,R015N209,R015N210,R015N211,R015N212,R015N213,R015N214,R015N229,R015N230,R015N231,R015N232,R015N233,R015N245,R015N246,R015N247,R015N248,R015N249,R015N261,True.intro⟩
end EFLQuadHallTree
