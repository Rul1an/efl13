module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B160
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R015N240plans : List Cert := [
]
theorem R015N240 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [28,21,19,16,10,8,8,0,0,0] [2,0,0,2,0,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N240plans <;> decide +kernel
def R015N241plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 7),(2, 3),(2, 8),(3, 6),(4, 9),(5, 6)],[],[(1, 7),(1, 5),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 8),(3, 6),(4, 9),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 7),(2, 3),(2, 8),(3, 6),(4, 6),(5, 9)],[],[(1, 7),(1, 5),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 8),(3, 6),(4, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 7),(2, 3),(2, 8),(3, 6),(4, 5),(6, 9)],[],[(1, 7),(1, 5),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 8),(3, 6),(4, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 7),(2, 3),(2, 8),(3, 5),(4, 6),(6, 9)],[],[(1, 7),(1, 5),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 8),(3, 5),(4, 6),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 7),(2, 3),(2, 8),(3, 4),(5, 6),(6, 9)],[],[(1, 7),(1, 5),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 8),(3, 4),(5, 6),(6, 9)]⟩]
theorem R015N241 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false]] 10 [29,20,18,16,10,9,8,0,0,0] [1,1,1,2,0,0,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N241plans <;> decide +kernel
def R015N242plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 7),(2, 3),(2, 6),(3, 6),(4, 8),(5, 9)],[],[(1, 7),(1, 5),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 6),(3, 6),(4, 8),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 7),(2, 3),(2, 6),(3, 5),(4, 8),(6, 9)],[],[(1, 7),(1, 5),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 6),(3, 5),(4, 8),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 7),(2, 3),(2, 6),(3, 4),(5, 8),(6, 9)],[],[(1, 7),(1, 5),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 6),(3, 4),(5, 8),(6, 9)]⟩]
theorem R015N242 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [29,20,18,17,10,8,8,0,0,0] [1,1,1,1,0,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N242plans <;> decide +kernel
def R015N243plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 7),(2, 3),(2, 5),(3, 6),(4, 8),(6, 9)],[],[(1, 7),(1, 5),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 5),(3, 6),(4, 8),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 7),(2, 3),(2, 5),(3, 4),(6, 8),(6, 9)],[],[(1, 7),(1, 5),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 5),(3, 4),(6, 8),(6, 9)]⟩]
theorem R015N243 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [29,20,19,16,10,8,8,0,0,0] [1,1,0,2,0,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N243plans <;> decide +kernel
def R015N244plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 7),(2, 3),(2, 4),(3, 6),(5, 8),(6, 9)],[],[(1, 7),(1, 5),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 4),(3, 6),(5, 8),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 7),(2, 3),(2, 4),(3, 5),(6, 8),(6, 9)],[],[(1, 7),(1, 5),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 4),(3, 5),(6, 8),(6, 9)]⟩]
theorem R015N244 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [29,21,18,16,10,8,8,0,0,0] [1,0,1,2,0,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N244plans <;> decide +kernel
theorem R015N233 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false]] 11 [19,14,10,9,8,5,4,4,0,0,0] [2,2,1,1,2,0,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,true,false,false,false],[false,false,false,true,false,true,false,false,false,false],[false,false,true,false,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R015N234,R015N235,R015N236,R015N237,R015N238,R015N239,R015N240,R015N241,R015N242,R015N243,R015N244,True.intro⟩
def R015N245plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 7),(2, 8),(3, 5),(3, 6),(4, 9)],[],[(2, 7),(2, 8),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(3, 6),(4, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 7),(2, 8),(3, 4),(3, 5),(6, 9)],[],[(2, 7),(2, 8),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(3, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 3),(2, 7),(3, 5),(4, 8),(6, 9)],[],[(2, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 8),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 3),(2, 7),(3, 4),(5, 8),(6, 9)],[],[(2, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 8),(6, 9)]⟩]
theorem R015N245 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [19,14,10,9,9,4,4,4,0,0,0] [2,2,1,1,1,1,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N245plans <;> decide +kernel
def R015N246plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 4),(1, 7),(2, 8),(2, 9),(3, 5),(3, 6),(5, 6)],[],[(1, 7),(1, 4),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 8),(2, 9),(3, 5),(3, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 4),(1, 7),(2, 5),(2, 8),(3, 5),(3, 6),(6, 9)],[],[(1, 7),(1, 4),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 5),(2, 8),(3, 5),(3, 6),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 4),(1, 7),(2, 3),(2, 8),(3, 5),(5, 6),(6, 9)],[],[(1, 7),(1, 4),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 8),(3, 5),(5, 6),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 4),(1, 7),(2, 3),(2, 5),(3, 6),(5, 8),(6, 9)],[],[(1, 7),(1, 4),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 5),(3, 6),(5, 8),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 4),(1, 7),(2, 3),(2, 5),(3, 5),(6, 8),(6, 9)],[],[(1, 7),(1, 4),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 5),(3, 5),(6, 8),(6, 9)]⟩]
theorem R015N246 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false]] 11 [19,14,11,8,8,5,4,4,0,0,0] [2,2,0,2,2,0,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N246plans <;> decide +kernel
end EFLQuadHallTree
