module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B205
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R024N003 : EFLQuadHall.Node [[false,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false]] 11 [11,11,10,10,10,9,8,4,4,0,0] [0,0,1,1,1,1,2,1,1,0,0] [2,2,2,2,2,2,2,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R024N004,True.intro⟩
def R024N010plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(5, 9),(6, 7),(7, 8),(8, 10)],[],[(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(1, 4),(5, 9),(6, 7),(7, 8),(8, 10)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(5, 7),(6, 9),(7, 8),(8, 10)],[],[(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(1, 4),(5, 7),(6, 9),(7, 8),(8, 10)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(5, 7),(6, 8),(7, 9),(8, 10)],[],[(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(1, 4),(5, 7),(6, 8),(7, 9),(8, 10)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(5, 7),(6, 7),(8, 9),(8, 10)],[],[(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(1, 4),(5, 7),(6, 7),(8, 9),(8, 10)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(5, 6),(7, 8),(7, 9),(8, 10)],[],[(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(1, 4),(5, 6),(7, 8),(7, 9),(8, 10)]⟩]
theorem R024N010 : EFLQuadHall.Node [[false,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [11,11,11,10,10,8,8,4,4,0,0] [0,0,0,1,1,2,2,1,1,0,0] [2,2,2,2,2,2,2,1,1,0,0] := by
  apply leaf _ _ _ _ _ R024N010plans <;> decide +kernel
theorem R024N001 : EFLQuadHall.Node [[false,true,true,true,true,true,false,false,false,false,false,false]] 12 [6,5,5,5,5,5,4,4,2,2,0,0] [3,1,1,1,1,1,2,2,1,1,0,0] [3,2,2,2,2,2,2,2,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[true,false,false,false,false,true,true,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R024N002,R024N003,R024N010,True.intro⟩
theorem R024N000 : EFLQuadHall.Node [] 13 [5,3,2,2,2,2,2,2,2,1,1,0,0] [5,3,2,2,2,2,2,2,2,1,1,0,0] [5,3,2,2,2,2,2,2,2,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,true,true,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R024N001,True.intro⟩
theorem R024 : EFLQuadHall.rootGood [5,3,2,2,2,2,2,2,2,1,1,0,0] := EFLQuadHall.root R024N000
def R025N000plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(1, 3),(1, 4),(1, 8),(2, 5),(2, 6),(2, 8),(7, 9)],[],[(1, 3),(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(1, 4),(1, 8),(2, 5),(2, 6),(2, 8),(7, 9)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(1, 3),(1, 4),(1, 8),(2, 5),(2, 6),(2, 7),(8, 9)],[],[(1, 3),(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(1, 4),(1, 8),(2, 5),(2, 6),(2, 7),(8, 9)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(1, 3),(1, 4),(1, 5),(2, 6),(2, 7),(2, 8),(8, 9)],[],[(1, 3),(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(1, 4),(1, 5),(2, 6),(2, 7),(2, 8),(8, 9)]⟩]
theorem R025N000 : EFLQuadHall.Node [] 13 [5,3,3,2,2,2,2,2,2,1,0,0,0] [5,3,3,2,2,2,2,2,2,1,0,0,0] [5,3,3,2,2,2,2,2,2,1,0,0,0] := by
  apply leaf _ _ _ _ _ R025N000plans <;> decide +kernel
theorem R025 : EFLQuadHall.rootGood [5,3,3,2,2,2,2,2,2,1,0,0,0] := EFLQuadHall.root R025N000
def R026N000plans : List Cert := [
]
theorem R026N000 : EFLQuadHall.Node [] 13 [5,3,3,3,2,2,2,2,2,0,0,0,0] [5,3,3,3,2,2,2,2,2,0,0,0,0] [5,3,3,3,2,2,2,2,2,0,0,0,0] := by
  apply leaf _ _ _ _ _ R026N000plans <;> decide +kernel
end EFLQuadHallTree
