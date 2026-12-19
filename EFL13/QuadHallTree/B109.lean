module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B093
public import EFL13.QuadHallTree.B098
public import EFL13.QuadHallTree.B100
public import EFL13.QuadHallTree.B107
public import EFL13.QuadHallTree.B108
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R011N145plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 8),(2, 5),(3, 6),(4, 9),(5, 7),(6, 7)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 5),(3, 6),(4, 9),(5, 7),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 8),(2, 5),(3, 6),(4, 7),(5, 9),(6, 7)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 5),(3, 6),(4, 7),(5, 9),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 8),(2, 5),(3, 6),(4, 7),(5, 7),(6, 9)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 5),(3, 6),(4, 7),(5, 7),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 8),(2, 5),(3, 6),(4, 7),(5, 6),(7, 9)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 5),(3, 6),(4, 7),(5, 6),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 8),(2, 5),(3, 6),(4, 6),(5, 7),(7, 9)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 5),(3, 6),(4, 6),(5, 7),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 8),(2, 5),(3, 6),(4, 5),(6, 7),(7, 9)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 5),(3, 6),(4, 5),(6, 7),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 8),(2, 5),(3, 5),(4, 6),(6, 7),(7, 9)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 5),(3, 5),(4, 6),(6, 7),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 8),(2, 5),(3, 4),(5, 6),(6, 7),(7, 9)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 5),(3, 4),(5, 6),(6, 7),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 8),(2, 4),(3, 5),(5, 6),(6, 7),(7, 9)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 4),(3, 5),(5, 6),(6, 7),(7, 9)]⟩]
theorem R011N145 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false]] 11 [15,15,10,8,8,8,5,4,0,0,0] [1,1,1,2,2,2,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N145plans <;> decide +kernel
def R011N147plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(3, 7),(4, 8),(5, 9),(6, 7)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 7),(4, 8),(5, 9),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(3, 7),(4, 8),(5, 7),(6, 9)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 7),(4, 8),(5, 7),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(3, 7),(4, 8),(5, 6),(7, 9)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 7),(4, 8),(5, 6),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(3, 7),(4, 7),(5, 8),(6, 9)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 7),(4, 7),(5, 8),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(3, 7),(4, 6),(5, 8),(7, 9)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 7),(4, 6),(5, 8),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(3, 7),(4, 5),(6, 8),(7, 9)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 7),(4, 5),(6, 8),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(3, 6),(4, 8),(5, 7),(7, 9)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 6),(4, 8),(5, 7),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(3, 6),(4, 7),(5, 8),(7, 9)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 6),(4, 7),(5, 8),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(3, 6),(4, 5),(7, 8),(7, 9)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 6),(4, 5),(7, 8),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(3, 5),(4, 8),(6, 7),(7, 9)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 5),(4, 8),(6, 7),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(3, 5),(4, 7),(6, 8),(7, 9)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 5),(4, 7),(6, 8),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(3, 5),(4, 6),(7, 8),(7, 9)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 5),(4, 6),(7, 8),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(3, 4),(5, 8),(6, 7),(7, 9)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 4),(5, 8),(6, 7),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(3, 4),(5, 7),(6, 8),(7, 9)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 4),(5, 7),(6, 8),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(3, 4),(5, 6),(7, 8),(7, 9)],[],[(2, 6),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 4),(5, 6),(7, 8),(7, 9)]⟩]
theorem R011N147 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false,false]] 10 [30,20,18,17,16,8,8,0,0,0] [1,1,1,1,2,1,1,0,0,0] [3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N147plans <;> decide +kernel
def R011N148plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 5),(3, 6),(4, 8),(6, 7),(7, 9)],[],[(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 6),(4, 8),(6, 7),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 5),(3, 6),(4, 7),(6, 8),(7, 9)],[],[(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 6),(4, 7),(6, 8),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 5),(3, 6),(4, 6),(7, 8),(7, 9)],[],[(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 6),(4, 6),(7, 8),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 5),(3, 4),(6, 7),(6, 8),(7, 9)],[],[(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 4),(6, 7),(6, 8),(7, 9)]⟩]
theorem R011N148 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,false,false,false,false,false,false]] 10 [30,20,19,16,16,8,8,0,0,0] [1,1,0,2,2,1,1,0,0,0] [3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N148plans <;> decide +kernel
def R011N149plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 4),(3, 6),(5, 8),(6, 7),(7, 9)],[],[(2, 4),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 6),(5, 8),(6, 7),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 4),(3, 6),(5, 7),(6, 8),(7, 9)],[],[(2, 4),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 6),(5, 7),(6, 8),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 4),(3, 6),(5, 6),(7, 8),(7, 9)],[],[(2, 4),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 6),(5, 6),(7, 8),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 4),(3, 5),(6, 7),(6, 8),(7, 9)],[],[(2, 4),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(3, 5),(6, 7),(6, 8),(7, 9)]⟩]
theorem R011N149 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,false,false,false,false,false,false,false,false]] 10 [30,21,18,16,16,8,8,0,0,0] [1,0,1,2,2,1,1,0,0,0] [3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N149plans <;> decide +kernel
theorem R011N146 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [15,15,10,9,8,8,4,4,0,0,0] [1,1,1,1,2,2,1,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,false,false,false,false,false,false],[false,false,true,false,false,false,false,false,false,false],[false,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R011N147,R011N148,R011N149,True.intro⟩
def R011N150plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(2, 5),(3, 6),(5, 8),(6, 7),(7, 9)],[],[(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 4),(3, 6),(5, 8),(6, 7),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(2, 5),(3, 6),(5, 7),(6, 8),(7, 9)],[],[(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 4),(3, 6),(5, 7),(6, 8),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(2, 5),(3, 6),(5, 6),(7, 8),(7, 9)],[],[(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 4),(3, 6),(5, 6),(7, 8),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(2, 5),(3, 5),(6, 7),(6, 8),(7, 9)],[],[(2, 5),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 4),(3, 5),(6, 7),(6, 8),(7, 9)]⟩]
theorem R011N150 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [15,15,11,8,8,8,4,4,0,0,0] [1,1,0,2,2,2,1,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N150plans <;> decide +kernel
theorem R011N130 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false]] 12 [9,7,7,5,4,4,4,2,2,0,0,0] [3,2,2,1,2,2,2,1,1,0,0,0] [4,3,3,2,2,2,2,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,false,false,true,true,false,false,false],[false,false,false,true,true,false,true,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,false,true,true,false,false,false],[false,false,true,true,false,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false],[true,false,false,true,false,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,true,false,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R011N131,R011N132,R011N133,R011N134,R011N135,R011N136,R011N137,R011N138,R011N142,R011N143,R011N144,R011N145,R011N146,R011N150,True.intro⟩
theorem R011N000 : EFLQuadHall.Node [] 13 [4,4,3,3,2,2,2,2,1,1,0,0,0] [4,4,3,3,2,2,2,2,1,1,0,0,0] [4,4,3,3,2,2,2,2,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,true,false,false,true,true,false,false,false],[false,false,false,true,true,true,false,true,false,false,false,false],[false,false,false,true,true,true,true,false,false,false,false,false],[false,true,false,true,false,false,false,true,true,false,false,false],[false,true,false,true,true,false,false,true,false,false,false,false],[false,true,false,true,true,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,true,true,false,false,false],[false,true,true,true,false,false,false,true,false,false,false,false],[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,true,true,false,false,false],[true,false,false,true,true,false,false,true,false,false,false,false],[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,true,true,false,false,false],[true,true,false,true,false,false,false,true,false,false,false,false],[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,true,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R011N001,R011N002,R011N003,R011N004,R011N005,R011N024,R011N025,R011N026,R011N041,R011N064,R011N065,R011N079,R011N080,R011N081,R011N100,R011N123,R011N130,True.intro⟩
end EFLQuadHallTree
