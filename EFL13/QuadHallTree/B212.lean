module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B210
public import EFL13.QuadHallTree.B211
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R028N011plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 8),(2, 4),(2, 7),(5, 9),(6, 7)],[],[(1, 8),(1, 2),(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(2, 4),(2, 7),(5, 9),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 8),(2, 4),(2, 7),(5, 7),(6, 9)],[],[(1, 8),(1, 2),(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(2, 4),(2, 7),(5, 7),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 8),(2, 4),(2, 7),(5, 6),(7, 9)],[],[(1, 8),(1, 2),(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(2, 4),(2, 7),(5, 6),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 8),(2, 4),(2, 5),(6, 7),(7, 9)],[],[(1, 8),(1, 2),(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(2, 4),(2, 5),(6, 7),(7, 9)]⟩]
theorem R028N011 : EFLQuadHall.Node [[true,false,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false]] 11 [13,11,10,10,10,8,5,4,0,0,0] [2,0,1,1,1,2,0,1,0,0,0] [3,2,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R028N011plans <;> decide +kernel
def R028N012plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 7),(2, 4),(2, 7),(5, 8),(6, 9)],[],[(2, 4),(0, 4),(0, 3),(0, 1),(0, 5),(0, 6),(1, 2),(1, 3),(1, 7),(2, 7),(5, 8),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 7),(2, 4),(2, 5),(6, 8),(7, 9)],[],[(2, 4),(0, 4),(0, 3),(0, 1),(0, 5),(0, 6),(1, 2),(1, 3),(1, 7),(2, 5),(6, 8),(7, 9)]⟩]
theorem R028N012 : EFLQuadHall.Node [[true,false,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false]] 11 [13,11,10,10,10,9,4,4,0,0,0] [2,0,1,1,1,1,1,1,0,0,0] [3,2,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R028N012plans <;> decide +kernel
def R028N013plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(2, 5),(2, 7),(6, 8),(7, 9)],[],[(2, 5),(0, 5),(0, 3),(0, 1),(0, 4),(0, 6),(1, 2),(1, 3),(1, 4),(2, 7),(6, 8),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(7, 8),(7, 9)],[],[(2, 5),(0, 5),(0, 3),(0, 1),(0, 4),(0, 6),(1, 2),(1, 3),(1, 4),(2, 6),(7, 8),(7, 9)]⟩]
theorem R028N013 : EFLQuadHall.Node [[true,false,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [13,11,11,10,10,8,4,4,0,0,0] [2,0,0,1,1,2,1,1,0,0,0] [3,2,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R028N013plans <;> decide +kernel
theorem R028N002 : EFLQuadHall.Node [[true,false,true,true,true,true,false,false,false,false,false,false]] 12 [9,6,5,5,5,5,4,2,2,0,0,0] [3,3,1,1,1,1,2,1,1,0,0,0] [4,3,2,2,2,2,2,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false,false],[false,true,false,false,false,false,true,true,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R028N003,R028N004,R028N005,R028N006,R028N007,R028N008,R028N009,R028N010,R028N011,R028N012,R028N013,True.intro⟩
theorem R028N000 : EFLQuadHall.Node [] 13 [5,4,3,2,2,2,2,2,1,1,0,0,0] [5,4,3,2,2,2,2,2,1,1,0,0,0] [5,4,3,2,2,2,2,2,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,true,true,true,true,true,false,false,false,false,false],[true,false,true,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R028N001,R028N002,True.intro⟩
theorem R028 : EFLQuadHall.rootGood [5,4,3,2,2,2,2,2,1,1,0,0,0] := EFLQuadHall.root R028N000
def R029N000plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 6),(0, 7),(1, 2),(1, 3),(1, 8),(2, 4),(2, 5),(3, 6),(3, 7)],[],[(1, 8),(1, 2),(0, 1),(0, 4),(0, 5),(0, 6),(0, 7),(1, 3),(2, 4),(2, 5),(3, 6),(3, 7)]⟩]
theorem R029N000 : EFLQuadHall.Node [] 13 [5,4,3,3,2,2,2,2,1,0,0,0,0] [5,4,3,3,2,2,2,2,1,0,0,0,0] [5,4,3,3,2,2,2,2,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R029N000plans <;> decide +kernel
theorem R029 : EFLQuadHall.rootGood [5,4,3,3,2,2,2,2,1,0,0,0,0] := EFLQuadHall.root R029N000
end EFLQuadHallTree
