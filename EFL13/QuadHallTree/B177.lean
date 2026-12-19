module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B174
public import EFL13.QuadHallTree.B175
public import EFL13.QuadHallTree.B176
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R016N104plans : List Cert := [
]
theorem R016N104 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [19,15,12,11,8,4,4,0,0,0,0] [2,1,3,0,2,1,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N104plans <;> decide +kernel
def R016N105plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 2),(1, 3),(1, 4),(2, 7),(2, 8),(3, 6),(4, 5),(4, 6)],[],[(2, 7),(2, 8),(0, 2),(0, 3),(0, 1),(0, 5),(1, 2),(1, 3),(1, 4),(3, 6),(4, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 2),(1, 3),(1, 4),(2, 4),(2, 7),(3, 6),(4, 6),(5, 8)],[],[(2, 7),(2, 4),(0, 2),(0, 3),(0, 1),(0, 5),(1, 2),(1, 3),(1, 4),(3, 6),(4, 6),(5, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 2),(1, 3),(1, 4),(2, 4),(2, 7),(3, 6),(4, 5),(6, 8)],[],[(2, 7),(2, 4),(0, 2),(0, 3),(0, 1),(0, 5),(1, 2),(1, 3),(1, 4),(3, 6),(4, 5),(6, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 2),(1, 3),(1, 4),(2, 4),(2, 7),(3, 5),(4, 6),(6, 8)],[],[(2, 7),(2, 4),(0, 2),(0, 3),(0, 1),(0, 5),(1, 2),(1, 3),(1, 4),(3, 5),(4, 6),(6, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 2),(1, 3),(1, 4),(2, 3),(2, 7),(4, 5),(4, 6),(6, 8)],[],[(2, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 5),(1, 2),(1, 3),(1, 4),(4, 5),(4, 6),(6, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(4, 6),(5, 7),(6, 8)],[],[(4, 6),(1, 4),(1, 3),(0, 1),(0, 3),(0, 2),(0, 5),(1, 2),(2, 3),(2, 4),(5, 7),(6, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(4, 5),(6, 7),(6, 8)],[],[(4, 5),(0, 5),(0, 3),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(6, 7),(6, 8)]⟩]
theorem R016N105 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,15,13,10,8,4,4,0,0,0,0] [2,1,2,1,2,1,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N105plans <;> decide +kernel
theorem R016N080 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false]] 12 [9,9,7,6,5,4,2,2,0,0,0,0] [3,3,2,3,1,2,1,1,0,0,0,0] [4,4,3,3,2,2,1,1,0,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false,false,false],[false,false,false,true,false,true,true,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R016N081,R016N082,R016N083,R016N084,R016N085,R016N086,R016N087,R016N088,R016N089,R016N090,R016N091,R016N092,R016N093,R016N094,R016N095,R016N096,R016N097,R016N098,R016N099,R016N100,R016N101,R016N102,R016N103,R016N104,R016N105,True.intro⟩
def R016N107plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 7),(1, 8),(2, 3),(2, 4),(2, 6),(3, 6),(4, 5)],[],[(1, 7),(1, 5),(0, 1),(0, 3),(0, 2),(0, 4),(1, 8),(2, 3),(2, 4),(2, 6),(3, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 7),(1, 8),(2, 3),(2, 4),(2, 6),(3, 5),(4, 6)],[],[(1, 7),(1, 5),(0, 1),(0, 3),(0, 2),(0, 4),(1, 8),(2, 3),(2, 4),(2, 6),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 7),(1, 8),(2, 3),(2, 4),(2, 5),(3, 6),(4, 6)],[],[(1, 7),(1, 5),(0, 1),(0, 3),(0, 2),(0, 4),(1, 8),(2, 3),(2, 4),(2, 5),(3, 6),(4, 6)]⟩]
theorem R016N107 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false,false]] 11 [18,14,14,9,8,5,5,0,0,0,0] [3,2,2,1,2,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N107plans <;> decide +kernel
def R016N108plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(2, 4),(2, 8),(3, 5),(4, 6)],[],[(1, 7),(1, 5),(0, 1),(0, 3),(0, 2),(0, 4),(1, 6),(2, 3),(2, 4),(2, 8),(3, 5),(4, 6)]⟩]
theorem R016N108 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false]] 11 [18,14,14,9,9,5,4,0,0,0,0] [3,2,2,1,1,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N108plans <;> decide +kernel
def R016N109plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 7),(1, 8),(2, 4),(2, 5),(2, 6),(3, 5),(4, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 8),(2, 4),(2, 5),(2, 6),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 7),(1, 8),(2, 3),(2, 5),(2, 6),(4, 5),(4, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 8),(2, 3),(2, 5),(2, 6),(4, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 7),(1, 8),(2, 3),(2, 4),(2, 5),(4, 6),(5, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 8),(2, 3),(2, 4),(2, 5),(4, 6),(5, 6)]⟩]
theorem R016N109 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false]] 11 [18,15,14,8,8,5,5,0,0,0,0] [3,1,2,2,2,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N109plans <;> decide +kernel
def R016N110plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 4),(2, 6),(2, 8),(3, 6),(4, 5)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 4),(2, 6),(2, 8),(3, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 4),(2, 6),(2, 8),(3, 5),(4, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 4),(2, 6),(2, 8),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 4),(2, 5),(2, 8),(3, 6),(4, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 4),(2, 5),(2, 8),(3, 6),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 3),(2, 6),(2, 8),(4, 5),(4, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 3),(2, 6),(2, 8),(4, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 3),(2, 4),(2, 8),(4, 6),(5, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 3),(2, 4),(2, 8),(4, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 3),(2, 4),(2, 6),(4, 6),(5, 8)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 3),(2, 4),(2, 6),(4, 6),(5, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 3),(2, 4),(2, 6),(4, 5),(6, 8)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 3),(2, 4),(2, 6),(4, 5),(6, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 3),(2, 4),(2, 5),(4, 6),(6, 8)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 3),(2, 4),(2, 5),(4, 6),(6, 8)]⟩]
theorem R016N110 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false]] 11 [18,15,14,9,8,5,4,0,0,0,0] [3,1,2,1,2,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N110plans <;> decide +kernel
def R016N111plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 6),(2, 4),(2, 7),(2, 8),(3, 5),(4, 6)],[],[(2, 7),(2, 4),(0, 2),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 6),(2, 8),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 6),(2, 3),(2, 7),(2, 8),(4, 5),(4, 6)],[],[(2, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 6),(2, 8),(4, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 6),(2, 3),(2, 4),(2, 7),(4, 5),(6, 8)],[],[(2, 7),(2, 3),(0, 2),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 6),(2, 4),(4, 5),(6, 8)]⟩]
theorem R016N111 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false]] 11 [18,15,14,9,9,4,4,0,0,0,0] [3,1,2,1,1,1,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N111plans <;> decide +kernel
end EFLQuadHallTree
