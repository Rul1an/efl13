module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B077
public import EFL13.QuadHallTree.B079
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R010N118 : EFLQuadHall.Node [[true,false,true,true,false,false,false,true,false,false,false,false]] 12 [9,6,5,5,4,4,4,3,2,2,0,0] [3,3,1,1,2,2,2,0,1,1,0,0] [4,3,2,2,2,2,2,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,false,false,false,true,true,false,false],[false,false,false,true,true,false,false,true,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,true,false,false,false,false,false,true,true,false,false],[false,true,false,true,false,false,false,true,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,true,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,true,true,false,false],[true,false,false,true,false,false,false,true,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,true,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R010N119,R010N120,R010N121,R010N122,R010N123,R010N124,R010N125,R010N126,R010N127,R010N128,R010N134,R010N140,R010N141,R010N142,True.intro⟩
def R010N144plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 8),(1, 9),(1, 10),(2, 3),(2, 6),(2, 7),(4, 6),(5, 7)],[],[(1, 8),(1, 9),(0, 1),(0, 3),(0, 4),(0, 5),(1, 10),(2, 3),(2, 6),(2, 7),(4, 6),(5, 7)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 8),(1, 9),(1, 10),(2, 3),(2, 6),(2, 7),(4, 5),(6, 7)],[],[(1, 8),(1, 9),(0, 1),(0, 3),(0, 4),(0, 5),(1, 10),(2, 3),(2, 6),(2, 7),(4, 5),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 8),(1, 9),(1, 10),(2, 3),(2, 4),(2, 6),(5, 7),(6, 7)],[],[(1, 8),(1, 9),(0, 1),(0, 3),(0, 4),(0, 5),(1, 10),(2, 3),(2, 4),(2, 6),(5, 7),(6, 7)]⟩]
theorem R010N144 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,false,false,true,true,true,false,false]] 11 [12,10,10,10,8,8,5,5,5,0,0] [3,1,1,1,2,2,0,0,0,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N144plans <;> decide +kernel
def R010N145plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 8),(1, 9),(2, 3),(2, 6),(2, 7),(4, 10),(5, 7)],[],[(1, 8),(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 9),(2, 3),(2, 6),(2, 7),(4, 10),(5, 7)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 8),(1, 9),(2, 3),(2, 6),(2, 7),(4, 7),(5, 10)],[],[(1, 8),(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 9),(2, 3),(2, 6),(2, 7),(4, 7),(5, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 8),(1, 9),(2, 3),(2, 6),(2, 7),(4, 5),(7, 10)],[],[(1, 8),(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 9),(2, 3),(2, 6),(2, 7),(4, 5),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 8),(1, 9),(2, 3),(2, 4),(2, 7),(5, 10),(6, 7)],[],[(1, 8),(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 9),(2, 3),(2, 4),(2, 7),(5, 10),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 8),(1, 9),(2, 3),(2, 4),(2, 7),(5, 7),(6, 10)],[],[(1, 8),(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 9),(2, 3),(2, 4),(2, 7),(5, 7),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 8),(1, 9),(2, 3),(2, 4),(2, 7),(5, 6),(7, 10)],[],[(1, 8),(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 9),(2, 3),(2, 4),(2, 7),(5, 6),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 8),(1, 9),(2, 3),(2, 4),(2, 6),(5, 7),(7, 10)],[],[(1, 8),(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 9),(2, 3),(2, 4),(2, 6),(5, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 8),(1, 9),(2, 3),(2, 4),(2, 5),(6, 7),(7, 10)],[],[(1, 8),(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 9),(2, 3),(2, 4),(2, 5),(6, 7),(7, 10)]⟩]
theorem R010N145 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,true,true,false,false,false]] 11 [12,10,10,10,9,8,5,5,4,0,0] [3,1,1,1,1,2,0,0,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N145plans <;> decide +kernel
def R010N146plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(1, 8),(2, 3),(2, 6),(2, 7),(4, 9),(5, 10)],[],[(1, 8),(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 6),(2, 7),(4, 9),(5, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(1, 8),(2, 3),(2, 4),(2, 6),(5, 9),(7, 10)],[],[(1, 8),(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 4),(2, 6),(5, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(1, 8),(2, 3),(2, 4),(2, 5),(6, 9),(7, 10)],[],[(1, 8),(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 4),(2, 5),(6, 9),(7, 10)]⟩]
theorem R010N146 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false]] 11 [12,10,10,10,9,9,5,4,4,0,0] [3,1,1,1,1,1,0,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N146plans <;> decide +kernel
def R010N147plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 8),(1, 9),(2, 4),(2, 6),(2, 7),(5, 10),(6, 7)],[],[(1, 8),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(1, 9),(2, 4),(2, 6),(2, 7),(5, 10),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 8),(1, 9),(2, 4),(2, 6),(2, 7),(5, 6),(7, 10)],[],[(1, 8),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(1, 9),(2, 4),(2, 6),(2, 7),(5, 6),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 8),(1, 9),(2, 4),(2, 5),(2, 6),(6, 7),(7, 10)],[],[(1, 8),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(1, 9),(2, 4),(2, 5),(2, 6),(6, 7),(7, 10)]⟩]
theorem R010N147 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,false,false,false,false,true,true,false,false,false]] 11 [12,11,10,10,8,8,5,5,4,0,0] [3,0,1,1,2,2,0,0,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N147plans <;> decide +kernel
def R010N148plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(1, 8),(2, 4),(2, 6),(2, 7),(5, 9),(7, 10)],[],[(1, 8),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(2, 4),(2, 6),(2, 7),(5, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(1, 8),(2, 4),(2, 5),(2, 7),(6, 9),(7, 10)],[],[(1, 8),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(2, 4),(2, 5),(2, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(1, 8),(2, 4),(2, 5),(2, 6),(7, 9),(7, 10)],[],[(1, 8),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(2, 4),(2, 5),(2, 6),(7, 9),(7, 10)]⟩]
theorem R010N148 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,false,true,false,false,false,false]] 11 [12,11,10,10,9,8,5,4,4,0,0] [3,0,1,1,1,2,0,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N148plans <;> decide +kernel
def R010N149plans : List Cert := [
]
theorem R010N149 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false]] 11 [12,11,10,10,9,9,4,4,4,0,0] [3,0,1,1,1,1,1,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N149plans <;> decide +kernel
def R010N150plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 8),(2, 5),(2, 6),(2, 7),(6, 9),(7, 10)],[],[(1, 8),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(1, 4),(2, 5),(2, 6),(2, 7),(6, 9),(7, 10)]⟩]
theorem R010N150 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false]] 11 [12,11,11,10,8,8,5,4,4,0,0] [3,0,0,1,2,2,0,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N150plans <;> decide +kernel
end EFLQuadHallTree
