module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B099
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R011N073plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 8),(1, 2),(1, 4),(1, 9),(2, 6),(2, 7),(3, 5),(3, 6),(3, 7)],[],[(0, 8),(0, 4),(0, 1),(0, 5),(1, 2),(1, 4),(1, 9),(2, 6),(2, 7),(3, 5),(3, 6),(3, 7)]⟩]
theorem R011N073 : EFLQuadHall.Node [[true,false,false,true,true,false,false,true,false,false,false,false],[true,false,true,false,false,false,false,true,false,false,false]] 11 [13,12,11,10,8,8,6,5,0,0,0] [2,3,0,1,2,2,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N073plans <;> decide +kernel
def R011N074plans : List Cert := [
]
theorem R011N074 : EFLQuadHall.Node [[true,false,false,true,true,false,false,true,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false]] 11 [13,12,11,10,9,8,6,4,0,0,0] [2,3,0,1,1,2,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N074plans <;> decide +kernel
def R011N075plans : List Cert := [
]
theorem R011N075 : EFLQuadHall.Node [[true,false,false,true,true,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [13,12,11,11,8,8,6,4,0,0,0] [2,3,0,0,2,2,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N075plans <;> decide +kernel
def R011N076plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 9),(2, 6),(2, 7),(3, 6),(3, 7),(4, 5)],[],[(0, 8),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 9),(2, 6),(2, 7),(3, 6),(3, 7),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 9),(2, 6),(2, 7),(3, 4),(3, 6),(5, 7)],[],[(0, 8),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 9),(2, 6),(2, 7),(3, 4),(3, 6),(5, 7)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 9),(2, 6),(2, 7),(3, 4),(3, 5),(6, 7)],[],[(0, 8),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 9),(2, 6),(2, 7),(3, 4),(3, 5),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 9),(2, 4),(2, 6),(3, 6),(3, 7),(5, 7)],[],[(0, 8),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 9),(2, 4),(2, 6),(3, 6),(3, 7),(5, 7)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 9),(2, 4),(2, 6),(3, 5),(3, 7),(6, 7)],[],[(0, 8),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 9),(2, 4),(2, 6),(3, 5),(3, 7),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 9),(2, 4),(2, 5),(3, 6),(3, 7),(6, 7)],[],[(0, 8),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 9),(2, 4),(2, 5),(3, 6),(3, 7),(6, 7)]⟩]
theorem R011N076 : EFLQuadHall.Node [[true,false,false,true,true,false,false,true,false,false,false,false],[true,true,false,false,false,false,false,true,false,false,false]] 11 [13,13,10,10,8,8,6,5,0,0,0] [2,2,1,1,2,2,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N076plans <;> decide +kernel
def R011N077plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 6),(2, 6),(2, 7),(3, 4),(3, 7),(5, 9)],[],[(0, 8),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 6),(2, 6),(2, 7),(3, 4),(3, 7),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 6),(2, 6),(2, 7),(3, 4),(3, 5),(7, 9)],[],[(0, 8),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 6),(2, 6),(2, 7),(3, 4),(3, 5),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 6),(2, 4),(2, 7),(3, 6),(3, 7),(5, 9)],[],[(0, 8),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 6),(2, 4),(2, 7),(3, 6),(3, 7),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 6),(2, 4),(2, 7),(3, 5),(3, 7),(6, 9)],[],[(0, 8),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 6),(2, 4),(2, 7),(3, 5),(3, 7),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 6),(2, 4),(2, 7),(3, 5),(3, 6),(7, 9)],[],[(0, 8),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 6),(2, 4),(2, 7),(3, 5),(3, 6),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 6),(2, 4),(2, 6),(3, 5),(3, 7),(7, 9)],[],[(0, 8),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 6),(2, 4),(2, 6),(3, 5),(3, 7),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 6),(2, 4),(2, 5),(3, 6),(3, 7),(7, 9)],[],[(0, 8),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 6),(2, 4),(2, 5),(3, 6),(3, 7),(7, 9)]⟩]
theorem R011N077 : EFLQuadHall.Node [[true,false,false,true,true,false,false,true,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false]] 11 [13,13,10,10,9,8,6,4,0,0,0] [2,2,1,1,1,2,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N077plans <;> decide +kernel
def R011N078plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 4),(2, 6),(2, 7),(3, 6),(3, 7),(5, 9)],[],[(0, 8),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 4),(2, 6),(2, 7),(3, 6),(3, 7),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 4),(2, 6),(2, 7),(3, 5),(3, 6),(7, 9)],[],[(0, 8),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 4),(2, 6),(2, 7),(3, 5),(3, 6),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(3, 6),(3, 7),(7, 9)],[],[(0, 8),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(3, 6),(3, 7),(7, 9)]⟩]
theorem R011N078 : EFLQuadHall.Node [[true,false,false,true,true,false,false,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [13,13,11,10,8,8,6,4,0,0,0] [2,2,0,1,2,2,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N078plans <;> decide +kernel
theorem R011N065 : EFLQuadHall.Node [[true,false,false,true,true,false,false,true,false,false,false,false]] 12 [9,6,6,5,5,4,4,3,2,0,0,0] [3,3,3,1,1,2,2,0,1,0,0,0] [4,3,3,2,2,2,2,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,true,true,false,true,false,false,false],[false,false,true,false,true,false,false,true,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,false,true,true,false,false,false,true,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,true,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,true,false,false,false,false,true,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,true,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R011N066,R011N067,R011N068,R011N069,R011N070,R011N071,R011N072,R011N073,R011N074,R011N075,R011N076,R011N077,R011N078,True.intro⟩
def R011N079plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 6),(1, 2),(1, 8),(1, 9),(2, 4),(2, 7),(3, 5),(3, 6),(3, 7)],[],[(1, 8),(1, 2),(0, 1),(0, 4),(0, 5),(0, 6),(1, 9),(2, 4),(2, 7),(3, 5),(3, 6),(3, 7)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 8),(2, 4),(2, 7),(3, 5),(3, 7),(6, 9)],[],[(1, 8),(1, 2),(0, 1),(0, 4),(0, 5),(0, 6),(1, 3),(2, 4),(2, 7),(3, 5),(3, 7),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 8),(2, 4),(2, 7),(3, 5),(3, 6),(7, 9)],[],[(1, 8),(1, 2),(0, 1),(0, 4),(0, 5),(0, 6),(1, 3),(2, 4),(2, 7),(3, 5),(3, 6),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 8),(2, 4),(2, 5),(3, 6),(3, 7),(7, 9)],[],[(1, 8),(1, 2),(0, 1),(0, 4),(0, 5),(0, 6),(1, 3),(2, 4),(2, 5),(3, 6),(3, 7),(7, 9)]⟩]
theorem R011N079 : EFLQuadHall.Node [[true,false,false,true,true,true,false,false,false,false,false,false]] 12 [9,6,6,5,5,5,4,2,2,0,0,0] [3,3,3,1,1,1,2,1,1,0,0,0] [4,3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N079plans <;> decide +kernel
end EFLQuadHallTree
