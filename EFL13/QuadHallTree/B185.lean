module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B183
public import EFL13.QuadHallTree.B184
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R019N032plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 5),(2, 7),(2, 8),(3, 4),(3, 5),(3, 9)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 7),(2, 8),(3, 4),(3, 5),(3, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 5),(2, 5),(2, 7),(3, 4),(3, 8),(3, 9)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 5),(2, 7),(3, 4),(3, 8),(3, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 5),(2, 4),(2, 7),(3, 5),(3, 8),(3, 9)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 4),(2, 7),(3, 5),(3, 8),(3, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 5),(2, 4),(2, 5),(3, 7),(3, 8),(3, 9)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 4),(2, 5),(3, 7),(3, 8),(3, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 5),(2, 3),(2, 7),(3, 8),(3, 9),(4, 5)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 7),(3, 8),(3, 9),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 5),(2, 3),(2, 7),(3, 5),(3, 8),(4, 9)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 7),(3, 5),(3, 8),(4, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 5),(2, 3),(2, 7),(3, 4),(3, 8),(5, 9)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 7),(3, 4),(3, 8),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 5),(2, 3),(2, 5),(3, 7),(3, 8),(4, 9)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 5),(3, 7),(3, 8),(4, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(3, 7),(3, 8),(5, 9)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(3, 7),(3, 8),(5, 9)]⟩]
theorem R019N032 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [19,17,10,9,6,4,4,4,0,0,0] [2,3,1,1,0,1,1,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N032plans <;> decide +kernel
def R019N033plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 4),(2, 5),(2, 7),(3, 5),(3, 8),(3, 9)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 5),(2, 7),(3, 5),(3, 8),(3, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 4),(2, 3),(2, 7),(3, 5),(3, 8),(5, 9)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 7),(3, 5),(3, 8),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 7),(3, 8),(5, 9)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 7),(3, 8),(5, 9)]⟩]
theorem R019N033 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,17,11,8,6,4,4,4,0,0,0] [2,3,0,2,0,1,1,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N033plans <;> decide +kernel
theorem R019N018 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false]] 12 [9,9,8,5,4,3,2,2,2,0,0,0] [3,3,4,1,2,0,1,1,1,0,0,0] [4,4,4,2,2,1,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,true,false,true,true,false,false,false,false],[false,false,true,false,false,true,true,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R019N019,R019N020,R019N021,R019N022,R019N023,R019N024,R019N025,R019N026,R019N027,R019N028,R019N029,R019N030,R019N031,R019N032,R019N033,True.intro⟩
def R019N035plans : List Cert := [
]
theorem R019N035 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false]] 11 [18,16,10,10,5,5,5,4,0,0,0] [3,4,1,1,0,0,0,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N035plans <;> decide +kernel
def R019N036plans : List Cert := [
]
theorem R019N036 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false]] 11 [18,16,11,10,5,5,4,4,0,0,0] [3,4,0,1,0,0,1,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N036plans <;> decide +kernel
def R019N037plans : List Cert := [
]
theorem R019N037 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false]] 11 [18,16,11,11,5,4,4,4,0,0,0] [3,4,0,0,0,1,1,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N037plans <;> decide +kernel
def R019N038plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 6),(1, 7),(2, 3),(2, 8),(2, 9),(3, 4),(3, 5)],[],[(1, 6),(1, 7),(0, 1),(0, 4),(0, 2),(0, 5),(1, 3),(2, 3),(2, 8),(2, 9),(3, 4),(3, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 6),(1, 7),(2, 3),(2, 4),(2, 8),(3, 5),(3, 9)],[],[(1, 6),(1, 7),(0, 1),(0, 4),(0, 2),(0, 5),(1, 3),(2, 3),(2, 4),(2, 8),(3, 5),(3, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 6),(1, 7),(2, 3),(2, 4),(2, 5),(3, 8),(3, 9)],[],[(1, 6),(1, 7),(0, 1),(0, 4),(0, 2),(0, 5),(1, 3),(2, 3),(2, 4),(2, 5),(3, 8),(3, 9)]⟩]
theorem R019N038 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false]] 11 [18,17,10,10,5,5,4,4,0,0,0] [3,3,1,1,0,0,1,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N038plans <;> decide +kernel
def R019N039plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 6),(2, 3),(2, 7),(2, 8),(3, 5),(3, 9)],[],[(1, 6),(1, 4),(0, 1),(0, 4),(0, 2),(0, 5),(1, 3),(2, 3),(2, 7),(2, 8),(3, 5),(3, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 6),(2, 3),(2, 5),(2, 7),(3, 8),(3, 9)],[],[(1, 6),(1, 4),(0, 1),(0, 4),(0, 2),(0, 5),(1, 3),(2, 3),(2, 5),(2, 7),(3, 8),(3, 9)]⟩]
theorem R019N039 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false]] 11 [18,17,11,10,5,4,4,4,0,0,0] [3,3,0,1,0,1,1,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N039plans <;> decide +kernel
end EFLQuadHallTree
