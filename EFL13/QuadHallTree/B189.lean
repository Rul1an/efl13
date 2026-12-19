module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B181
public import EFL13.QuadHallTree.B187
public import EFL13.QuadHallTree.B188
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R019N064plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 6),(2, 7),(2, 8),(3, 5),(3, 9),(4, 5)],[],[(1, 6),(2, 7),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 8),(3, 5),(3, 9),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 6),(2, 7),(2, 8),(3, 4),(3, 5),(5, 9)],[],[(1, 6),(2, 7),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 8),(3, 4),(3, 5),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 6),(2, 5),(2, 7),(3, 8),(3, 9),(4, 5)],[],[(1, 6),(2, 7),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 5),(3, 8),(3, 9),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 6),(2, 5),(2, 7),(3, 5),(3, 8),(4, 9)],[],[(1, 6),(2, 7),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 5),(3, 5),(3, 8),(4, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 6),(2, 5),(2, 7),(3, 4),(3, 8),(5, 9)],[],[(1, 6),(2, 7),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 5),(3, 4),(3, 8),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 6),(2, 4),(2, 7),(3, 5),(3, 8),(5, 9)],[],[(1, 6),(2, 7),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 4),(3, 5),(3, 8),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 6),(2, 4),(2, 5),(3, 7),(3, 8),(5, 9)],[],[(1, 6),(3, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 4),(2, 5),(3, 8),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 6),(2, 3),(2, 7),(3, 8),(4, 5),(5, 9)],[],[(1, 6),(2, 7),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 3),(3, 8),(4, 5),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 6),(2, 3),(2, 7),(3, 5),(4, 8),(5, 9)],[],[(1, 6),(2, 7),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 3),(3, 5),(4, 8),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 6),(2, 3),(2, 7),(3, 4),(5, 8),(5, 9)],[],[(1, 6),(2, 7),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(2, 3),(3, 4),(5, 8),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 6),(2, 3),(2, 5),(3, 7),(4, 8),(5, 9)],[],[(1, 6),(3, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 5),(4, 8),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 6),(2, 3),(2, 4),(3, 7),(5, 8),(5, 9)],[],[(1, 6),(3, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 2),(2, 3),(2, 4),(5, 8),(5, 9)]⟩]
theorem R019N064 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false]] 11 [19,19,10,8,5,4,4,4,0,0,0] [2,2,1,2,0,1,1,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N064plans <;> decide +kernel
def R019N065plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(2, 7),(3, 8),(3, 9),(4, 5)],[],[(2, 6),(2, 7),(0, 2),(0, 4),(0, 1),(0, 3),(1, 2),(1, 3),(1, 5),(3, 8),(3, 9),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(2, 7),(3, 5),(3, 8),(4, 9)],[],[(2, 6),(2, 7),(0, 2),(0, 4),(0, 1),(0, 3),(1, 2),(1, 3),(1, 5),(3, 5),(3, 8),(4, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 6),(2, 7),(3, 4),(3, 8),(5, 9)],[],[(2, 6),(2, 7),(0, 2),(0, 4),(0, 1),(0, 3),(1, 2),(1, 3),(1, 5),(3, 4),(3, 8),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 5),(2, 6),(3, 7),(3, 8),(4, 9)],[],[(2, 6),(2, 5),(0, 2),(0, 4),(0, 1),(0, 3),(1, 2),(1, 3),(1, 5),(3, 7),(3, 8),(4, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 4),(2, 6),(3, 7),(3, 8),(5, 9)],[],[(2, 6),(2, 4),(0, 2),(0, 4),(0, 1),(0, 3),(1, 2),(1, 3),(1, 5),(3, 7),(3, 8),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(2, 3),(2, 6),(3, 7),(4, 8),(5, 9)],[],[(2, 6),(3, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(4, 8),(5, 9)]⟩]
theorem R019N065 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [19,19,10,9,4,4,4,4,0,0,0] [2,2,1,1,1,1,1,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N065plans <;> decide +kernel
def R019N066plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(2, 6),(2, 7),(3, 5),(3, 8),(5, 9)],[],[(2, 6),(2, 7),(0, 2),(0, 4),(0, 1),(0, 3),(1, 2),(1, 3),(1, 4),(3, 5),(3, 8),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(3, 7),(3, 8),(5, 9)],[],[(2, 6),(2, 5),(0, 2),(0, 4),(0, 1),(0, 3),(1, 2),(1, 3),(1, 4),(3, 7),(3, 8),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(2, 3),(2, 6),(3, 7),(5, 8),(5, 9)],[],[(2, 6),(3, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 3),(1, 4),(5, 8),(5, 9)]⟩]
theorem R019N066 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,19,11,8,4,4,4,4,0,0,0] [2,2,0,2,1,1,1,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N066plans <;> decide +kernel
theorem R019N055 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false]] 12 [9,9,9,5,4,2,2,2,2,0,0,0] [3,3,3,1,2,1,1,1,1,0,0,0] [4,4,4,2,2,1,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R019N056,R019N057,R019N058,R019N059,R019N060,R019N061,R019N062,R019N063,R019N064,R019N065,R019N066,True.intro⟩
theorem R019N000 : EFLQuadHall.Node [] 13 [4,4,4,4,2,2,1,1,1,1,0,0,0] [4,4,4,4,2,2,1,1,1,1,0,0,0] [4,4,4,4,2,2,1,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,true,false,false,false],[false,false,false,true,false,true,true,true,false,false,false,false],[false,false,false,true,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false,false],[true,false,false,true,false,true,true,false,false,false,false,false],[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,true,false,false,false,false,false],[true,true,false,true,false,true,false,false,false,false,false,false],[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,true,false,false,true,false,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R019N001,R019N002,R019N003,R019N004,R019N005,R019N006,R019N007,R019N018,R019N034,R019N046,R019N055,True.intro⟩
theorem R019 : EFLQuadHall.rootGood [4,4,4,4,2,2,1,1,1,1,0,0,0] := EFLQuadHall.root R019N000
def R020N001plans : List Cert := [
]
theorem R020N001 : EFLQuadHall.Node [[false,false,false,false,true,true,true,true,false,false,false,false]] 12 [8,8,8,6,5,3,3,3,0,0,0,0] [4,4,4,3,1,0,0,0,0,0,0,0] [4,4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N001plans <;> decide +kernel
def R020N002plans : List Cert := [
]
theorem R020N002 : EFLQuadHall.Node [[false,false,false,true,false,true,true,true,false,false,false,false]] 12 [8,8,8,7,4,3,3,3,0,0,0,0] [4,4,4,2,2,0,0,0,0,0,0,0] [4,4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N002plans <;> decide +kernel
end EFLQuadHallTree
