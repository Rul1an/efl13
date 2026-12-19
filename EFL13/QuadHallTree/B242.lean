module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R064N000plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 4),(2, 6),(3, 6),(4, 5)],[],[(2, 6),(1, 2),(0, 2),(0, 7),(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(3, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 4),(2, 6),(3, 5),(4, 6)],[],[(2, 6),(1, 2),(0, 2),(0, 7),(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 4),(2, 5),(3, 6),(4, 6)],[],[(2, 5),(1, 2),(0, 2),(0, 5),(0, 1),(0, 3),(0, 4),(0, 7),(1, 3),(1, 4),(3, 6),(4, 6)]⟩]
theorem R064N000 : EFLQuadHall.Node [] 13 [6,4,3,3,3,2,2,1,0,0,0,0,0] [6,4,3,3,3,2,2,1,0,0,0,0,0] [6,4,3,3,3,2,2,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R064N000plans <;> decide +kernel
theorem R064 : EFLQuadHall.rootGood [6,4,3,3,3,2,2,1,0,0,0,0,0] := EFLQuadHall.root R064N000
def R065N000plans : List Cert := [
]
theorem R065N000 : EFLQuadHall.Node [] 13 [6,4,3,3,3,3,2,0,0,0,0,0,0] [6,4,3,3,3,3,2,0,0,0,0,0,0] [6,4,3,3,3,3,2,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R065N000plans <;> decide +kernel
theorem R065 : EFLQuadHall.rootGood [6,4,3,3,3,3,2,0,0,0,0,0,0] := EFLQuadHall.root R065N000
def R066N001plans : List Cert := [
]
theorem R066N001 : EFLQuadHall.Node [[false,false,true,true,false,true,true,true,true,false,false,false]] 12 [8,8,5,5,4,3,3,3,3,0,0,0] [4,4,1,1,2,0,0,0,0,0,0,0] [4,4,2,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R066N001plans <;> decide +kernel
def R066N002plans : List Cert := [
]
theorem R066N002 : EFLQuadHall.Node [[false,false,true,true,true,true,true,true,false,false,false,false]] 12 [8,8,5,5,5,3,3,3,2,0,0,0] [4,4,1,1,1,0,0,0,1,0,0,0] [4,4,2,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R066N002plans <;> decide +kernel
def R066N003plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 6),(0, 7),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5)],[(0, 3)],[(0, 6),(0, 7),(0, 8),(0, 1),(0, 9),(1, 4),(1, 2),(1, 5),(2, 3),(2, 4),(2, 5)]⟩]
theorem R066N003 : EFLQuadHall.Node [[true,false,true,false,false,true,true,true,true,false,false,false]] 12 [9,8,5,4,4,3,3,3,3,0,0,0] [3,4,1,2,2,0,0,0,0,0,0,0] [4,4,2,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R066N003plans <;> decide +kernel
def R066N004plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 6),(0, 7),(0, 8),(1, 2),(1, 5),(1, 9),(2, 3),(2, 4),(2, 5)],[],[(1, 9),(1, 5),(1, 2),(0, 1),(0, 6),(0, 3),(0, 4),(0, 7),(0, 8),(2, 3),(2, 4),(2, 5)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 6),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(2, 4),(2, 5),(2, 9)],[],[(2, 9),(2, 4),(1, 2),(1, 3),(1, 5),(0, 1),(0, 3),(0, 4),(0, 6),(0, 7),(0, 8),(2, 5)]⟩]
theorem R066N004 : EFLQuadHall.Node [[true,false,true,true,false,true,true,true,false,false,false,false]] 12 [9,8,5,5,4,3,3,3,2,0,0,0] [3,4,1,1,2,0,0,0,1,0,0,0] [4,4,2,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R066N004plans <;> decide +kernel
end EFLQuadHallTree
