module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B164
public import EFL13.QuadHallTree.B167
public import EFL13.QuadHallTree.B171
public import EFL13.QuadHallTree.B177
public import EFL13.QuadHallTree.B178
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R016N106 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false]] 12 [9,9,7,7,4,4,2,2,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0,0] [4,4,3,3,2,2,1,1,0,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,false,true,true,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R016N107,R016N108,R016N109,R016N110,R016N111,R016N112,R016N113,R016N114,R016N115,R016N116,R016N117,R016N118,R016N119,True.intro⟩
theorem R016N000 : EFLQuadHall.Node [] 13 [4,4,4,3,3,2,2,1,1,0,0,0,0] [4,4,4,3,3,2,2,1,1,0,0,0,0] [4,4,4,3,3,2,2,1,1,0,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,true,true,true,true,false,false,false,false],[false,false,true,false,true,false,true,true,false,false,false,false],[false,false,true,false,true,true,true,false,false,false,false,false],[false,false,true,true,false,false,true,true,false,false,false,false],[false,false,true,true,true,false,true,false,false,false,false,false],[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,true,true,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false,false],[true,false,true,false,false,false,true,true,false,false,false,false],[true,false,true,false,true,false,true,false,false,false,false,false],[true,false,true,false,true,true,false,false,false,false,false,false],[true,false,true,true,false,false,true,false,false,false,false,false],[true,false,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false,false],[true,true,false,false,true,false,true,false,false,false,false,false],[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,true,false,false,false,false,false],[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R016N001,R016N002,R016N003,R016N004,R016N005,R016N006,R016N007,R016N008,R016N009,R016N010,R016N031,R016N032,R016N043,R016N062,R016N063,R016N064,R016N065,R016N080,R016N106,True.intro⟩
theorem R016 : EFLQuadHall.rootGood [4,4,4,3,3,2,2,1,1,0,0,0,0] := EFLQuadHall.root R016N000
def R017N001plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 6),(0, 7),(1, 2),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(5, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 6),(1, 3),(1, 4),(1, 2),(1, 5),(2, 3),(2, 4),(2, 5),(5, 6)]⟩]
theorem R017N001 : EFLQuadHall.Node [[false,false,true,true,false,true,true,false,false,false,false,false]] 12 [8,8,7,7,6,5,3,0,0,0,0,0] [4,4,2,2,3,1,0,0,0,0,0,0] [4,4,3,3,3,2,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R017N001plans <;> decide +kernel
def R017N002plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 3),(1, 4),(1, 5),(1, 6),(2, 3),(2, 4),(2, 5),(2, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 5),(1, 6),(2, 3),(2, 4),(2, 5),(2, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 4),(1, 6),(2, 3),(2, 4),(2, 5),(5, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 2),(1, 6),(2, 3),(2, 4),(2, 5),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 2),(1, 5),(2, 3),(2, 4),(2, 6),(5, 6)]⟩]
theorem R017N002 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false]] 12 [8,8,7,7,7,4,3,0,0,0,0,0] [4,4,2,2,2,2,0,0,0,0,0,0] [4,4,3,3,3,2,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R017N002plans <;> decide +kernel
def R017N003plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(1, 4),(1, 5),(1, 7),(2, 3),(2, 4),(2, 5),(2, 6)],[],[(1, 7),(1, 3),(0, 3),(0, 4),(0, 5),(0, 6),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(2, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(1, 4),(1, 5),(1, 6),(2, 3),(2, 4),(2, 5),(2, 7)],[],[(2, 7),(2, 3),(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(1, 4),(1, 5),(1, 6),(2, 4),(2, 5)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(1, 7),(2, 3),(2, 4),(2, 5),(5, 6)],[],[(1, 7),(1, 3),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 4),(2, 3),(2, 4),(2, 5),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 7),(5, 6)],[],[(2, 7),(2, 3),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(1, 5),(2, 4),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(6, 7)],[],[(6, 7),(0, 6),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 2),(1, 5),(2, 3),(2, 4),(2, 5)]⟩]
theorem R017N003 : EFLQuadHall.Node [[false,false,true,true,true,true,false,false,false,false,false,false]] 12 [8,8,7,7,7,5,2,0,0,0,0,0] [4,4,2,2,2,1,1,0,0,0,0,0] [4,4,3,3,3,2,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R017N003plans <;> decide +kernel
def R017N004plans : List Cert := [
]
theorem R017N004 : EFLQuadHall.Node [[true,false,true,false,false,true,true,false,false,false,false,false]] 12 [9,8,7,6,6,5,3,0,0,0,0,0] [3,4,2,3,3,1,0,0,0,0,0,0] [4,4,3,3,3,2,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R017N004plans <;> decide +kernel
def R017N005plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(2, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(2, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(2, 5),(4, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 3),(2, 4),(2, 5),(4, 6),(5, 6)]⟩]
theorem R017N005 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false]] 12 [9,8,7,7,6,4,3,0,0,0,0,0] [3,4,2,2,3,2,0,0,0,0,0,0] [4,4,3,3,3,2,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R017N005plans <;> decide +kernel
end EFLQuadHallTree
