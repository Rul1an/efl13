module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B061
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R009N097 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false]] 12 [9,5,5,5,4,4,4,2,2,2,2,0] [3,1,1,1,2,2,2,1,1,1,1,0] [4,2,2,2,2,2,2,1,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,true,true,false,false],[false,false,false,true,false,false,true,true,false,false,false],[false,false,false,true,true,false,true,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false],[true,false,false,true,false,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R009N098,R009N099,R009N109,R009N114,R009N115,R009N116,R009N117,R009N118,R009N119,R009N120,True.intro⟩
theorem R009N000 : EFLQuadHall.Node [] 13 [4,4,2,2,2,2,2,2,1,1,1,1,0] [4,4,2,2,2,2,2,2,1,1,1,1,0] [4,4,2,2,2,2,2,2,1,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,false,true,true,true,true,false],[false,true,false,false,false,false,false,true,true,true,false,false],[false,true,true,false,false,false,false,true,true,false,false,false],[false,true,true,true,false,false,false,true,false,false,false,false],[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,true,true,true,false,false],[true,true,false,false,false,false,false,true,true,false,false,false],[true,true,true,false,false,false,false,true,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R009N001,R009N002,R009N007,R009N021,R009N038,R009N060,R009N061,R009N075,R009N097,True.intro⟩
theorem R009 : EFLQuadHall.rootGood [4,4,2,2,2,2,2,2,1,1,1,1,0] := EFLQuadHall.root R009N000
def R010N001plans : List Cert := [
.peel ⟨[(0, 3),(0, 8),(0, 9),(0, 10),(1, 4),(1, 5),(1, 6),(1, 7),(2, 4),(2, 5),(2, 6),(3, 7)],[],[(0, 8),(0, 3),(0, 9),(0, 10),(2, 4),(1, 4),(1, 5),(1, 6),(1, 7),(2, 5),(2, 6),(3, 7)]⟩,
.peel ⟨[(0, 3),(0, 8),(0, 9),(0, 10),(1, 4),(1, 5),(1, 6),(1, 7),(2, 3),(2, 4),(2, 5),(6, 7)],[],[(0, 8),(0, 3),(0, 9),(0, 10),(2, 3),(2, 4),(1, 4),(1, 5),(1, 6),(1, 7),(2, 5),(6, 7)]⟩,
.peel ⟨[(0, 3),(0, 8),(0, 9),(0, 10),(1, 3),(1, 4),(1, 5),(1, 6),(2, 4),(2, 5),(2, 7),(6, 7)],[],[(0, 8),(0, 3),(0, 9),(0, 10),(1, 3),(1, 4),(1, 5),(1, 6),(2, 4),(2, 5),(2, 7),(6, 7)]⟩,
.peel ⟨[(0, 3),(0, 8),(0, 9),(0, 10),(1, 2),(1, 4),(1, 5),(1, 6),(2, 4),(2, 7),(3, 7),(5, 6)],[],[(0, 8),(0, 3),(0, 9),(0, 10),(2, 4),(1, 2),(1, 4),(1, 5),(1, 6),(2, 7),(3, 7),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 8),(0, 9),(0, 10),(1, 2),(1, 4),(1, 5),(1, 6),(2, 4),(2, 7),(3, 5),(6, 7)],[],[(0, 8),(0, 3),(0, 9),(0, 10),(2, 4),(1, 2),(1, 4),(1, 5),(1, 6),(2, 7),(3, 5),(6, 7)]⟩,
.peel ⟨[(0, 3),(0, 8),(0, 9),(0, 10),(1, 2),(1, 4),(1, 5),(1, 6),(2, 4),(2, 5),(3, 7),(6, 7)],[],[(0, 8),(0, 3),(0, 9),(0, 10),(2, 4),(1, 2),(1, 4),(1, 5),(1, 6),(2, 5),(3, 7),(6, 7)]⟩,
.peel ⟨[(0, 3),(0, 8),(0, 9),(0, 10),(1, 2),(1, 4),(1, 5),(1, 6),(2, 3),(2, 7),(4, 7),(5, 6)],[],[(0, 8),(0, 3),(0, 9),(0, 10),(2, 3),(1, 2),(1, 4),(1, 5),(1, 6),(2, 7),(4, 7),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 8),(0, 9),(0, 10),(1, 2),(1, 4),(1, 5),(1, 6),(2, 3),(2, 7),(4, 5),(6, 7)],[],[(0, 8),(0, 3),(0, 9),(0, 10),(2, 3),(1, 2),(1, 4),(1, 5),(1, 6),(2, 7),(4, 5),(6, 7)]⟩,
.peel ⟨[(0, 3),(0, 8),(0, 9),(0, 10),(1, 2),(1, 4),(1, 5),(1, 6),(2, 3),(2, 4),(5, 7),(6, 7)],[],[(0, 8),(0, 3),(0, 9),(0, 10),(2, 3),(1, 2),(1, 4),(1, 5),(1, 6),(2, 4),(5, 7),(6, 7)]⟩,
.peel ⟨[(0, 3),(0, 8),(0, 9),(0, 10),(1, 2),(1, 3),(1, 4),(1, 5),(2, 6),(2, 7),(4, 6),(5, 7)],[],[(0, 8),(0, 3),(0, 9),(0, 10),(1, 3),(1, 2),(1, 4),(1, 5),(2, 6),(2, 7),(4, 6),(5, 7)]⟩,
.peel ⟨[(0, 3),(0, 8),(0, 9),(0, 10),(1, 2),(1, 3),(1, 4),(1, 5),(2, 6),(2, 7),(4, 5),(6, 7)],[],[(0, 8),(0, 3),(0, 9),(0, 10),(1, 3),(1, 2),(1, 4),(1, 5),(2, 6),(2, 7),(4, 5),(6, 7)]⟩,
.peel ⟨[(0, 3),(0, 8),(0, 9),(0, 10),(1, 2),(1, 3),(1, 4),(1, 5),(2, 4),(2, 6),(5, 7),(6, 7)],[],[(0, 8),(0, 3),(0, 9),(0, 10),(1, 3),(1, 2),(1, 4),(1, 5),(2, 4),(2, 6),(5, 7),(6, 7)]⟩]
theorem R010N001 : EFLQuadHall.Node [[false,false,true,false,false,false,false,true,true,true,false,false]] 12 [8,6,5,4,4,4,4,3,3,3,0,0] [4,3,1,2,2,2,2,0,0,0,0,0] [4,3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N001plans <;> decide +kernel
def R010N003plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 8),(0, 9),(1, 5),(1, 6),(1, 7),(1, 10),(2, 5),(2, 6),(2, 7),(3, 4)],[],[(0, 8),(0, 3),(0, 4),(0, 9),(1, 10),(1, 5),(1, 6),(1, 7),(2, 5),(2, 6),(2, 7),(3, 4)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 8),(0, 9),(1, 5),(1, 6),(1, 7),(1, 10),(2, 3),(2, 5),(2, 6),(4, 7)],[],[(0, 8),(0, 3),(0, 4),(0, 9),(1, 10),(1, 5),(1, 6),(1, 7),(2, 3),(2, 5),(2, 6),(4, 7)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 8),(0, 9),(1, 5),(1, 6),(1, 7),(1, 10),(2, 3),(2, 4),(2, 5),(6, 7)],[],[(0, 8),(0, 3),(0, 4),(0, 9),(1, 10),(1, 5),(1, 6),(1, 7),(2, 3),(2, 4),(2, 5),(6, 7)]⟩]
theorem R010N003 : EFLQuadHall.Node [[false,false,true,true,false,false,false,true,true,false,false,false],[false,false,false,true,true,true,false,false,true,false,false]] 11 [12,10,10,9,9,9,6,6,5,0,0] [3,1,1,1,1,1,0,0,0,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N003plans <;> decide +kernel
def R010N004plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 8),(0, 9),(1, 3),(1, 5),(1, 6),(1, 10),(2, 5),(2, 6),(2, 7),(4, 7)],[],[(0, 8),(0, 3),(0, 4),(0, 9),(1, 3),(1, 5),(1, 6),(1, 10),(2, 5),(2, 6),(2, 7),(4, 7)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 8),(0, 9),(1, 3),(1, 5),(1, 6),(1, 10),(2, 4),(2, 5),(2, 7),(6, 7)],[],[(0, 8),(0, 3),(0, 4),(0, 9),(1, 3),(1, 5),(1, 6),(1, 10),(2, 4),(2, 5),(2, 7),(6, 7)]⟩]
theorem R010N004 : EFLQuadHall.Node [[false,false,true,true,false,false,false,true,true,false,false,false],[false,true,false,true,true,false,false,false,true,false,false]] 11 [12,11,10,9,9,8,6,6,5,0,0] [3,0,1,1,1,2,0,0,0,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N004plans <;> decide +kernel
def R010N005plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 8),(0, 9),(1, 3),(1, 5),(1, 6),(1, 7),(2, 5),(2, 6),(2, 7),(4, 10)],[],[(0, 8),(0, 3),(0, 4),(0, 9),(1, 3),(1, 5),(1, 6),(1, 7),(2, 5),(2, 6),(2, 7),(4, 10)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 8),(0, 9),(1, 3),(1, 5),(1, 6),(1, 7),(2, 4),(2, 5),(2, 6),(7, 10)],[],[(0, 8),(0, 3),(0, 4),(0, 9),(1, 3),(1, 5),(1, 6),(1, 7),(2, 4),(2, 5),(2, 6),(7, 10)]⟩]
theorem R010N005 : EFLQuadHall.Node [[false,false,true,true,false,false,false,true,true,false,false,false],[false,true,false,true,true,true,false,false,false,false,false]] 11 [12,11,10,9,9,9,6,6,4,0,0] [3,0,1,1,1,1,0,0,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N005plans <;> decide +kernel
def R010N006plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(1, 10),(2, 5),(2, 6),(2, 7),(6, 7)],[],[(0, 8),(0, 3),(0, 4),(0, 9),(1, 3),(1, 4),(1, 5),(1, 10),(2, 5),(2, 6),(2, 7),(6, 7)]⟩]
theorem R010N006 : EFLQuadHall.Node [[false,false,true,true,false,false,false,true,true,false,false,false],[false,true,true,true,false,false,false,false,true,false,false]] 11 [12,11,11,9,8,8,6,6,5,0,0] [3,0,0,1,2,2,0,0,0,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N006plans <;> decide +kernel
end EFLQuadHallTree
