module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B128
public import EFL13.QuadHallTree.B130
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R014N110 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false]] 12 [9,9,5,5,4,4,2,2,2,2,0,0] [3,3,1,1,2,2,1,1,1,1,0,0] [4,4,2,2,2,2,1,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,true,false,true,true,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R014N111,R014N112,R014N113,R014N114,R014N115,R014N116,R014N117,R014N118,R014N119,R014N120,R014N129,R014N130,R014N131,R014N132,True.intro⟩
theorem R014N000 : EFLQuadHall.Node [] 13 [4,4,4,2,2,2,2,1,1,1,1,0,0] [4,4,4,2,2,2,2,1,1,1,1,0,0] [4,4,4,2,2,2,2,1,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,true,true,true,false,false],[false,false,true,false,false,false,true,true,true,false,false,false],[false,false,true,true,false,false,true,true,false,false,false,false],[false,false,true,true,true,false,true,false,false,false,false,false],[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,false,true,true,true,false,false,false],[true,false,true,false,false,false,true,true,false,false,false,false],[true,false,true,true,false,false,true,false,false,false,false,false],[true,false,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false,false],[true,true,true,false,false,false,true,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R014N001,R014N002,R014N003,R014N017,R014N032,R014N033,R014N034,R014N046,R014N061,R014N074,R014N081,R014N110,True.intro⟩
theorem R014 : EFLQuadHall.rootGood [4,4,4,2,2,2,2,1,1,1,1,0,0] := EFLQuadHall.root R014N000
def R015N001plans : List Cert := [
.peel ⟨[(0, 4),(0, 7),(0, 8),(0, 9),(1, 2),(1, 3),(1, 5),(1, 6),(2, 3),(2, 5),(2, 6),(3, 4)],[],[(0, 7),(0, 4),(0, 8),(0, 9),(3, 4),(1, 3),(1, 5),(1, 2),(1, 6),(2, 3),(2, 5),(2, 6)]⟩,
.peel ⟨[(0, 4),(0, 7),(0, 8),(0, 9),(1, 2),(1, 3),(1, 5),(1, 6),(2, 3),(2, 4),(2, 5),(3, 6)],[],[(0, 7),(0, 4),(0, 8),(0, 9),(2, 4),(2, 3),(1, 2),(1, 3),(1, 5),(1, 6),(2, 5),(3, 6)]⟩,
.peel ⟨[(0, 4),(0, 7),(0, 8),(0, 9),(1, 2),(1, 3),(1, 4),(1, 5),(2, 3),(2, 5),(2, 6),(3, 6)],[],[(0, 7),(0, 4),(0, 8),(0, 9),(1, 4),(1, 3),(1, 2),(1, 5),(2, 3),(2, 5),(2, 6),(3, 6)]⟩]
theorem R015N001 : EFLQuadHall.Node [[false,false,false,true,false,false,true,true,true,false,false,false]] 12 [8,8,6,5,4,4,3,3,3,0,0,0] [4,4,3,1,2,2,0,0,0,0,0,0] [4,4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N001plans <;> decide +kernel
def R015N002plans : List Cert := [
.peel ⟨[(0, 4),(0, 5),(0, 7),(0, 8),(1, 2),(1, 3),(1, 6),(1, 9),(2, 3),(2, 4),(2, 6),(3, 5)],[],[(0, 7),(0, 4),(0, 5),(0, 8),(1, 9),(1, 3),(1, 2),(1, 6),(2, 3),(2, 4),(2, 6),(3, 5)]⟩,
.peel ⟨[(0, 4),(0, 5),(0, 7),(0, 8),(1, 2),(1, 3),(1, 6),(1, 9),(2, 3),(2, 4),(2, 5),(3, 6)],[],[(0, 7),(0, 4),(0, 5),(0, 8),(1, 9),(1, 3),(1, 2),(1, 6),(2, 3),(2, 4),(2, 5),(3, 6)]⟩,
.peel ⟨[(0, 4),(0, 5),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(1, 9),(2, 3),(2, 5),(2, 6),(3, 6)],[],[(0, 7),(0, 4),(0, 5),(0, 8),(1, 4),(1, 3),(1, 2),(1, 9),(2, 3),(2, 5),(2, 6),(3, 6)]⟩,
.peel ⟨[(0, 4),(0, 5),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(1, 6),(2, 3),(2, 6),(2, 9),(3, 5)],[],[(0, 7),(0, 4),(0, 5),(0, 8),(1, 4),(1, 3),(1, 2),(1, 6),(2, 3),(2, 6),(2, 9),(3, 5)]⟩,
.peel ⟨[(0, 4),(0, 5),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(1, 6),(2, 3),(2, 5),(2, 9),(3, 6)],[],[(0, 7),(0, 4),(0, 5),(0, 8),(1, 4),(1, 3),(1, 2),(1, 6),(2, 3),(2, 5),(2, 9),(3, 6)]⟩,
.peel ⟨[(0, 4),(0, 5),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(1, 5),(2, 3),(2, 6),(2, 9),(3, 6)],[],[(0, 7),(0, 4),(0, 5),(0, 8),(1, 4),(1, 3),(1, 2),(1, 5),(2, 3),(2, 6),(2, 9),(3, 6)]⟩]
theorem R015N002 : EFLQuadHall.Node [[false,false,false,true,true,false,true,true,false,false,false,false]] 12 [8,8,6,5,5,4,3,3,2,0,0,0] [4,4,3,1,1,2,0,0,1,0,0,0] [4,4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N002plans <;> decide +kernel
def R015N003plans : List Cert := [
.peel ⟨[(0, 4),(0, 5),(0, 6),(0, 7),(1, 2),(1, 3),(1, 8),(1, 9),(2, 3),(2, 4),(2, 5),(3, 6)],[],[(0, 7),(0, 4),(0, 5),(0, 6),(1, 8),(1, 3),(1, 2),(1, 9),(2, 3),(2, 4),(2, 5),(3, 6)]⟩,
.peel ⟨[(0, 4),(0, 5),(0, 6),(0, 7),(1, 2),(1, 3),(1, 4),(1, 8),(2, 3),(2, 5),(2, 9),(3, 6)],[],[(0, 7),(0, 4),(0, 5),(0, 6),(1, 4),(1, 3),(1, 2),(1, 8),(2, 3),(2, 5),(2, 9),(3, 6)]⟩,
.peel ⟨[(0, 4),(0, 5),(0, 6),(0, 7),(1, 2),(1, 3),(1, 4),(1, 5),(2, 3),(2, 8),(2, 9),(3, 6)],[],[(0, 7),(0, 4),(0, 5),(0, 6),(1, 4),(1, 3),(1, 2),(1, 5),(2, 3),(2, 8),(2, 9),(3, 6)]⟩]
theorem R015N003 : EFLQuadHall.Node [[false,false,false,true,true,true,true,false,false,false,false,false]] 12 [8,8,6,5,5,5,3,2,2,0,0,0] [4,4,3,1,1,1,0,1,1,0,0,0] [4,4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N003plans <;> decide +kernel
def R015N004plans : List Cert := [
.peel ⟨[(0, 3),(0, 7),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(1, 6),(2, 3),(2, 4),(2, 5),(2, 6)],[],[(0, 7),(0, 3),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(1, 6),(2, 3),(2, 4),(2, 5),(2, 6)]⟩,
.peel ⟨[(0, 3),(0, 7),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(1, 6),(2, 3),(2, 4),(2, 5),(3, 6)],[],[(0, 7),(0, 3),(0, 8),(0, 9),(2, 3),(2, 4),(1, 2),(1, 4),(1, 5),(1, 6),(2, 5),(3, 6)]⟩,
.peel ⟨[(0, 3),(0, 7),(0, 8),(0, 9),(1, 2),(1, 3),(1, 4),(1, 5),(2, 4),(2, 5),(2, 6),(3, 6)],[],[(0, 7),(0, 3),(0, 8),(0, 9),(1, 3),(1, 4),(1, 2),(1, 5),(2, 4),(2, 5),(2, 6),(3, 6)]⟩,
.peel ⟨[(0, 3),(0, 7),(0, 8),(0, 9),(1, 2),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 8),(0, 9),(1, 3),(1, 4),(1, 2),(1, 5),(2, 3),(2, 4),(2, 6),(5, 6)]⟩]
theorem R015N004 : EFLQuadHall.Node [[false,false,true,false,false,false,true,true,true,false,false,false]] 12 [8,8,7,4,4,4,3,3,3,0,0,0] [4,4,2,2,2,2,0,0,0,0,0,0] [4,4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N004plans <;> decide +kernel
def R015N006plans : List Cert := [
]
theorem R015N006 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[false,false,true,true,true,false,false,true,false,false,false]] 11 [16,14,11,9,9,6,6,5,0,0,0] [4,2,0,1,1,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N006plans <;> decide +kernel
end EFLQuadHallTree
