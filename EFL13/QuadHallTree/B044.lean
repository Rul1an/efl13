module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B040
public import EFL13.QuadHallTree.B043
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R006N074plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(2, 4),(2, 5),(6, 7),(6, 9),(7, 8),(8, 10)],[],[(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 4),(2, 5),(6, 7),(6, 9),(7, 8),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(2, 4),(2, 5),(6, 7),(6, 8),(7, 9),(8, 10)],[],[(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 4),(2, 5),(6, 7),(6, 8),(7, 9),(8, 10)]⟩]
theorem R006N074 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [22,21,19,16,16,16,8,8,0,0] [0,0,0,2,2,2,1,1,0,0] [2,2,2,2,2,2,1,1,0,0] := by
  apply leaf _ _ _ _ _ R006N074plans <;> decide +kernel
theorem R006N070 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false,false]] 11 [14,11,10,9,8,8,8,4,4,0,0] [2,0,1,1,2,2,2,1,1,0,0] [3,2,2,2,2,2,2,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R006N071,R006N072,R006N073,R006N074,True.intro⟩
def R006N075plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 4),(2, 5),(2, 6),(5, 9),(6, 7),(7, 8),(8, 10)],[],[(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(1, 4),(2, 5),(2, 6),(5, 9),(6, 7),(7, 8),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 4),(2, 5),(2, 6),(5, 7),(6, 9),(7, 8),(8, 10)],[],[(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(1, 4),(2, 5),(2, 6),(5, 7),(6, 9),(7, 8),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 4),(2, 5),(2, 6),(5, 7),(6, 8),(7, 9),(8, 10)],[],[(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(1, 4),(2, 5),(2, 6),(5, 7),(6, 8),(7, 9),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 4),(2, 5),(2, 6),(5, 7),(6, 7),(8, 9),(8, 10)],[],[(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(1, 4),(2, 5),(2, 6),(5, 7),(6, 7),(8, 9),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 4),(2, 5),(2, 6),(5, 6),(7, 8),(7, 9),(8, 10)],[],[(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(1, 4),(2, 5),(2, 6),(5, 6),(7, 8),(7, 9),(8, 10)]⟩]
theorem R006N075 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false,false]] 11 [14,11,11,8,8,8,8,4,4,0,0] [2,0,0,2,2,2,2,1,1,0,0] [3,2,2,2,2,2,2,1,1,0,0] := by
  apply leaf _ _ _ _ _ R006N075plans <;> decide +kernel
theorem R006N048 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false]] 12 [7,7,5,5,4,4,4,4,2,2,0,0] [2,2,1,1,2,2,2,2,1,1,0,0] [3,3,2,2,2,2,2,2,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R006N049,R006N070,R006N075,True.intro⟩
theorem R006N000 : EFLQuadHall.Node [] 13 [4,3,3,2,2,2,2,2,2,1,1,0,0] [4,3,3,2,2,2,2,2,2,1,1,0,0] [4,3,3,2,2,2,2,2,2,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,true,true,false,false,false,false,true,true,false,false],[false,false,true,true,true,false,false,false,true,false,false,false],[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,true,true,false,false],[true,false,true,true,false,false,false,false,true,false,false,false],[true,false,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,true,true,false,false],[true,true,true,false,false,false,false,false,true,false,false,false],[true,true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R006N001,R006N005,R006N010,R006N011,R006N014,R006N025,R006N035,R006N036,R006N048,True.intro⟩
theorem R006 : EFLQuadHall.rootGood [4,3,3,2,2,2,2,2,2,1,1,0,0] := EFLQuadHall.root R006N000
def R007N001plans : List Cert := [
]
theorem R007N001 : EFLQuadHall.Node [[false,false,false,true,true,true,false,false,true,false,false,false]] 12 [6,6,6,5,5,5,4,4,3,0,0,0] [3,3,3,1,1,1,2,2,0,0,0,0] [3,3,3,2,2,2,2,2,1,0,0,0] := by
  apply leaf _ _ _ _ _ R007N001plans <;> decide +kernel
def R007N002plans : List Cert := [
]
theorem R007N002 : EFLQuadHall.Node [[false,false,false,true,true,true,true,false,false,false,false,false]] 12 [6,6,6,5,5,5,5,4,2,0,0,0] [3,3,3,1,1,1,1,2,1,0,0,0] [3,3,3,2,2,2,2,2,1,0,0,0] := by
  apply leaf _ _ _ _ _ R007N002plans <;> decide +kernel
end EFLQuadHallTree
