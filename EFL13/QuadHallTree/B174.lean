module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B172
public import EFL13.QuadHallTree.B173
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R016N065 : EFLQuadHall.Node [[true,true,true,false,false,false,true,false,false,false,false,false]] 12 [9,9,7,6,4,4,3,2,0,0,0,0] [3,3,2,3,2,2,0,1,0,0,0,0] [4,4,3,3,2,2,1,1,0,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,true,false,true,false,false,false,false],[false,false,true,true,false,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,true,false,true,false,false,true,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,true,false,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R016N066,R016N067,R016N068,R016N069,R016N070,R016N071,R016N072,R016N073,R016N074,R016N075,R016N076,R016N077,R016N078,R016N079,True.intro⟩
def R016N081plans : List Cert := [
]
theorem R016N081 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false]] 11 [18,14,12,10,9,5,5,0,0,0,0] [3,2,3,1,1,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N081plans <;> decide +kernel
def R016N082plans : List Cert := [
]
theorem R016N082 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false,false]] 11 [18,14,12,11,8,5,5,0,0,0,0] [3,2,3,0,2,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N082plans <;> decide +kernel
def R016N083plans : List Cert := [
]
theorem R016N083 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false]] 11 [18,14,12,11,9,5,4,0,0,0,0] [3,2,3,0,1,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N083plans <;> decide +kernel
def R016N084plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 4),(1, 7),(1, 8),(2, 3),(2, 4),(2, 6),(3, 6),(4, 5)],[],[(1, 7),(1, 4),(0, 1),(0, 3),(0, 2),(0, 5),(1, 8),(2, 3),(2, 4),(2, 6),(3, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 4),(1, 7),(1, 8),(2, 3),(2, 4),(2, 6),(3, 5),(4, 6)],[],[(1, 7),(1, 4),(0, 1),(0, 3),(0, 2),(0, 5),(1, 8),(2, 3),(2, 4),(2, 6),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 4),(1, 7),(1, 8),(2, 3),(2, 4),(2, 5),(3, 6),(4, 6)],[],[(1, 7),(1, 4),(0, 1),(0, 3),(0, 2),(0, 5),(1, 8),(2, 3),(2, 4),(2, 5),(3, 6),(4, 6)]⟩]
theorem R016N084 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false,false]] 11 [18,14,13,10,8,5,5,0,0,0,0] [3,2,2,1,2,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N084plans <;> decide +kernel
def R016N085plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 4),(1, 6),(1, 7),(2, 3),(2, 4),(2, 8),(3, 6),(4, 5)],[],[(1, 7),(1, 4),(0, 1),(0, 3),(0, 2),(0, 5),(1, 6),(2, 3),(2, 4),(2, 8),(3, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 4),(1, 6),(1, 7),(2, 3),(2, 4),(2, 8),(3, 5),(4, 6)],[],[(1, 7),(1, 4),(0, 1),(0, 3),(0, 2),(0, 5),(1, 6),(2, 3),(2, 4),(2, 8),(3, 5),(4, 6)]⟩]
theorem R016N085 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false]] 11 [18,14,13,10,9,5,4,0,0,0,0] [3,2,2,1,1,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N085plans <;> decide +kernel
def R016N086plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 5),(1, 4),(1, 5),(1, 7),(2, 3),(2, 4),(2, 8),(3, 6),(4, 6)],[],[(1, 7),(1, 4),(0, 1),(0, 3),(0, 2),(0, 5),(1, 5),(2, 3),(2, 4),(2, 8),(3, 6),(4, 6)]⟩]
theorem R016N086 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false]] 11 [18,14,13,11,8,5,4,0,0,0,0] [3,2,2,0,2,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N086plans <;> decide +kernel
def R016N087plans : List Cert := [
]
theorem R016N087 : EFLQuadHall.Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false]] 11 [18,14,13,11,9,4,4,0,0,0,0] [3,2,2,0,1,1,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N087plans <;> decide +kernel
end EFLQuadHallTree
