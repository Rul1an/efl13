module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B236
public import EFL13.QuadHallTree.B238
public import EFL13.QuadHallTree.B239
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R062N032plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 4),(2, 6),(5, 8),(6, 9)],[],[(2, 6),(1, 2),(0, 2),(0, 7),(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(5, 8),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 4),(2, 5),(6, 8),(6, 9)],[],[(2, 5),(1, 2),(0, 2),(0, 5),(0, 1),(0, 3),(0, 4),(0, 7),(1, 3),(1, 4),(6, 8),(6, 9)]⟩]
theorem R062N032 : EFLQuadHall.Node [[true,true,true,true,true,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [15,11,11,10,8,6,4,4,0,0,0] [1,0,0,1,2,0,1,1,0,0,0] [3,2,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R062N032plans <;> decide +kernel
theorem R062N021 : EFLQuadHall.Node [[true,true,true,true,true,false,true,false,false,false,false,false]] 12 [9,7,5,5,5,4,3,2,2,0,0,0] [3,2,1,1,1,2,0,1,1,0,0,0] [4,3,2,2,2,2,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,true,false,true,true,false,false,false],[false,true,false,false,false,false,true,true,false,false,false],[false,true,false,false,true,false,true,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false],[true,false,false,false,true,false,true,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R062N022,R062N023,R062N024,R062N025,R062N026,R062N027,R062N028,R062N029,R062N030,R062N031,R062N032,True.intro⟩
def R062N033plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(1, 8),(1, 9),(2, 3),(2, 4),(5, 6)],[],[(1, 7),(1, 8),(1, 9),(0, 1),(2, 3),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(2, 4),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(1, 7),(1, 8),(2, 4),(2, 5),(6, 9)],[],[(1, 7),(1, 3),(1, 8),(0, 1),(0, 3),(0, 2),(0, 4),(0, 5),(0, 6),(2, 4),(2, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 7),(1, 8),(2, 3),(4, 9),(5, 6)],[],[(1, 7),(1, 2),(1, 8),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(2, 3),(4, 9),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 7),(1, 8),(2, 3),(4, 5),(6, 9)],[],[(1, 7),(1, 2),(1, 8),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(2, 3),(4, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 7),(2, 4),(5, 8),(6, 9)],[],[(1, 7),(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(2, 4),(5, 8),(6, 9)]⟩]
theorem R062N033 : EFLQuadHall.Node [[true,true,true,true,true,true,false,false,false,false,false,false]] 12 [9,7,5,5,5,5,2,2,2,0,0,0] [3,2,1,1,1,1,1,1,1,0,0,0] [4,3,2,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R062N033plans <;> decide +kernel
theorem R062N000 : EFLQuadHall.Node [] 13 [6,4,3,2,2,2,2,1,1,1,0,0,0] [6,4,3,2,2,2,2,1,1,1,0,0,0] [6,4,3,2,2,2,2,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,true,true,true,false,true,true,true,false,false,false],[false,false,true,true,true,true,true,true,false,false,false,false],[false,true,true,true,false,false,true,true,true,false,false,false],[false,true,true,true,true,false,true,true,false,false,false,false],[false,true,true,true,true,true,true,false,false,false,false,false],[true,false,true,true,false,false,true,true,true,false,false,false],[true,false,true,true,true,false,true,true,false,false,false,false],[true,false,true,true,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,true,true,true,false,false,false],[true,true,true,true,false,false,true,true,false,false,false,false],[true,true,true,true,true,false,true,false,false,false,false,false],[true,true,true,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R062N001,R062N002,R062N003,R062N004,R062N005,R062N006,R062N007,R062N008,R062N009,R062N010,R062N021,R062N033,True.intro⟩
theorem R062 : EFLQuadHall.rootGood [6,4,3,2,2,2,2,1,1,1,0,0,0] := EFLQuadHall.root R062N000
def R063N001plans : List Cert := [
]
theorem R063N001 : EFLQuadHall.Node [[false,true,false,true,true,true,true,true,false,false,false,false]] 12 [8,7,6,5,5,5,3,3,0,0,0,0] [4,2,3,1,1,1,0,0,0,0,0,0] [4,3,3,2,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R063N001plans <;> decide +kernel
def R063N002plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(1, 6),(2, 6),(3, 5)],[],[(2, 6),(1, 2),(0, 2),(0, 7),(0, 3),(0, 4),(0, 5),(0, 8),(1, 3),(1, 4),(1, 6),(3, 5)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(1, 6),(2, 5),(3, 6)],[],[(2, 5),(1, 2),(0, 2),(0, 5),(0, 3),(0, 4),(0, 7),(0, 8),(1, 3),(1, 4),(1, 6),(3, 6)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(1, 5),(2, 6),(3, 6)],[],[(2, 6),(1, 2),(0, 2),(0, 7),(0, 3),(0, 4),(0, 5),(0, 8),(1, 3),(1, 4),(1, 5),(3, 6)]⟩]
theorem R063N002 : EFLQuadHall.Node [[false,true,true,true,true,false,true,true,false,false,false,false]] 12 [8,7,7,5,5,4,3,3,0,0,0,0] [4,2,2,1,1,2,0,0,0,0,0,0] [4,3,3,2,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R063N002plans <;> decide +kernel
def R063N003plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(1, 2),(1, 3),(1, 4),(1, 8),(2, 5),(3, 6)],[],[(1, 8),(1, 2),(1, 3),(1, 4),(2, 5),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(3, 6)]⟩]
theorem R063N003 : EFLQuadHall.Node [[false,true,true,true,true,true,true,false,false,false,false,false]] 12 [8,7,7,5,5,5,3,2,0,0,0,0] [4,2,2,1,1,1,0,1,0,0,0,0] [4,3,3,2,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R063N003plans <;> decide +kernel
end EFLQuadHallTree
