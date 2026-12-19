module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B101
public import EFL13.QuadHallTree.B102
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R011N098plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 8),(1, 2),(1, 3),(1, 5),(2, 4),(3, 6),(3, 7),(5, 9),(6, 7)],[],[(0, 8),(0, 2),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(2, 4),(3, 6),(3, 7),(5, 9),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 8),(1, 2),(1, 3),(1, 5),(2, 4),(3, 6),(3, 7),(5, 6),(7, 9)],[],[(0, 8),(0, 2),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(2, 4),(3, 6),(3, 7),(5, 6),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 8),(1, 2),(1, 3),(1, 5),(2, 4),(3, 5),(3, 6),(6, 7),(7, 9)],[],[(0, 8),(0, 2),(0, 1),(0, 4),(1, 2),(1, 3),(1, 5),(2, 4),(3, 5),(3, 6),(6, 7),(7, 9)]⟩]
theorem R011N098 : EFLQuadHall.Node [[true,true,false,true,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,false,false,false,false,false,false,false,false]] 10 [26,21,18,16,16,12,8,0,0,0] [2,0,1,2,2,0,1,0,0,0] [3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N098plans <;> decide +kernel
theorem R011N095 : EFLQuadHall.Node [[true,true,false,true,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [15,13,10,9,8,8,6,4,0,0,0] [1,2,1,1,2,2,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,false,false,false,false,false,false],[false,false,true,false,false,false,false,false,false,false],[false,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R011N096,R011N097,R011N098,True.intro⟩
def R011N099plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 8),(1, 2),(1, 3),(1, 4),(2, 5),(3, 6),(3, 7),(5, 9),(6, 7)],[],[(0, 8),(0, 2),(0, 1),(0, 4),(1, 2),(1, 3),(1, 4),(2, 5),(3, 6),(3, 7),(5, 9),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 8),(1, 2),(1, 3),(1, 4),(2, 5),(3, 6),(3, 7),(5, 6),(7, 9)],[],[(0, 8),(0, 2),(0, 1),(0, 4),(1, 2),(1, 3),(1, 4),(2, 5),(3, 6),(3, 7),(5, 6),(7, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 8),(1, 2),(1, 3),(1, 4),(2, 5),(3, 5),(3, 6),(6, 7),(7, 9)],[],[(0, 8),(0, 2),(0, 1),(0, 4),(1, 2),(1, 3),(1, 4),(2, 5),(3, 5),(3, 6),(6, 7),(7, 9)]⟩]
theorem R011N099 : EFLQuadHall.Node [[true,true,false,true,false,false,false,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [15,13,11,8,8,8,6,4,0,0,0] [1,2,0,2,2,2,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N099plans <;> decide +kernel
theorem R011N081 : EFLQuadHall.Node [[true,true,false,true,false,false,false,true,false,false,false,false]] 12 [9,7,6,5,4,4,4,3,2,0,0,0] [3,2,3,1,2,2,2,0,1,0,0,0] [4,3,3,2,2,2,2,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,true,false,false,true,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,true,false,false,false,true,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,true,false,true,false,false,false,true,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,true,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,true,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,true,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,true,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R011N082,R011N083,R011N084,R011N085,R011N086,R011N087,R011N088,R011N089,R011N090,R011N091,R011N092,R011N093,R011N094,R011N095,R011N099,True.intro⟩
def R011N101plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 6),(1, 8),(1, 9),(2, 6),(2, 7),(3, 4),(3, 5),(3, 7)],[],[(1, 8),(1, 6),(0, 1),(0, 2),(0, 4),(0, 5),(1, 9),(2, 6),(2, 7),(3, 4),(3, 5),(3, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 6),(1, 8),(1, 9),(2, 4),(2, 7),(3, 5),(3, 6),(3, 7)],[],[(1, 8),(1, 6),(0, 1),(0, 2),(0, 4),(0, 5),(1, 9),(2, 4),(2, 7),(3, 5),(3, 6),(3, 7)]⟩]
theorem R011N101 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,true,true,false,false,false]] 11 [14,12,10,10,9,8,5,5,0,0,0] [2,3,1,1,1,2,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N101plans <;> decide +kernel
def R011N102plans : List Cert := [
]
theorem R011N102 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false]] 11 [14,12,10,10,9,9,5,4,0,0,0] [2,3,1,1,1,1,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N102plans <;> decide +kernel
def R011N103plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 4),(1, 8),(1, 9),(2, 6),(2, 7),(3, 5),(3, 6),(3, 7)],[],[(1, 8),(1, 4),(0, 1),(0, 2),(0, 4),(0, 5),(1, 9),(2, 6),(2, 7),(3, 5),(3, 6),(3, 7)]⟩]
theorem R011N103 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,false,false,false,true,true,false,false,false]] 11 [14,12,11,10,8,8,5,5,0,0,0] [2,3,0,1,2,2,0,0,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N103plans <;> decide +kernel
def R011N104plans : List Cert := [
]
theorem R011N104 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,false,true,false,true,false,false,false,false]] 11 [14,12,11,10,9,8,5,4,0,0,0] [2,3,0,1,1,2,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N104plans <;> decide +kernel
end EFLQuadHallTree
