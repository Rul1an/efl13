module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R015N183plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 7),(2, 6),(2, 8),(2, 9),(3, 5),(3, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 4),(0, 2),(0, 5),(1, 4),(2, 6),(2, 8),(2, 9),(3, 5),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 7),(2, 3),(2, 8),(2, 9),(3, 6),(5, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 4),(0, 2),(0, 5),(1, 4),(2, 3),(2, 8),(2, 9),(3, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 7),(2, 3),(2, 6),(2, 8),(3, 6),(5, 9)],[],[(1, 7),(1, 3),(0, 1),(0, 4),(0, 2),(0, 5),(1, 4),(2, 3),(2, 6),(2, 8),(3, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 7),(2, 3),(2, 6),(2, 8),(3, 5),(6, 9)],[],[(1, 7),(1, 3),(0, 1),(0, 4),(0, 2),(0, 5),(1, 4),(2, 3),(2, 6),(2, 8),(3, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 7),(2, 3),(2, 5),(2, 8),(3, 6),(6, 9)],[],[(1, 7),(1, 3),(0, 1),(0, 4),(0, 2),(0, 5),(1, 4),(2, 3),(2, 5),(2, 8),(3, 6),(6, 9)]⟩]
theorem R015N183 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false]] 11 [18,13,11,10,8,5,4,4,0,0,0] [3,2,0,1,2,0,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N183plans <;> decide +kernel
def R015N184plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 6),(2, 7),(2, 8),(2, 9),(3, 5),(3, 6)],[],[(2, 7),(2, 8),(0, 2),(0, 4),(0, 1),(0, 5),(1, 3),(1, 4),(1, 6),(2, 9),(3, 5),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 6),(2, 3),(2, 7),(2, 8),(3, 6),(5, 9)],[],[(2, 7),(2, 3),(0, 2),(0, 4),(0, 1),(0, 5),(1, 3),(1, 4),(1, 6),(2, 8),(3, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 6),(2, 3),(2, 7),(2, 8),(3, 5),(6, 9)],[],[(2, 7),(2, 3),(0, 2),(0, 4),(0, 1),(0, 5),(1, 3),(1, 4),(1, 6),(2, 8),(3, 5),(6, 9)]⟩]
theorem R015N184 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false]] 11 [18,13,11,10,9,4,4,4,0,0,0] [3,2,0,1,1,1,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N184plans <;> decide +kernel
def R015N185plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 5),(2, 3),(2, 7),(2, 8),(3, 6),(6, 9)],[],[(2, 7),(2, 3),(0, 2),(0, 4),(0, 1),(0, 5),(1, 3),(1, 4),(1, 5),(2, 8),(3, 6),(6, 9)]⟩]
theorem R015N185 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [18,13,11,11,8,4,4,4,0,0,0] [3,2,0,0,2,1,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N185plans <;> decide +kernel
def R015N186plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 7),(1, 8),(2, 6),(2, 9),(3, 4),(3, 5),(3, 6)],[],[(1, 7),(1, 8),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 6),(2, 9),(3, 4),(3, 5),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 7),(1, 8),(2, 3),(2, 9),(3, 4),(3, 6),(5, 6)],[],[(1, 7),(1, 8),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 3),(2, 9),(3, 4),(3, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 7),(1, 8),(2, 3),(2, 6),(3, 4),(3, 6),(5, 9)],[],[(1, 7),(1, 8),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 3),(2, 6),(3, 4),(3, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 7),(1, 8),(2, 3),(2, 6),(3, 4),(3, 5),(6, 9)],[],[(1, 7),(1, 8),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 3),(2, 6),(3, 4),(3, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 7),(1, 8),(2, 3),(2, 4),(3, 5),(3, 6),(6, 9)],[],[(1, 7),(1, 8),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 3),(2, 4),(3, 5),(3, 6),(6, 9)]⟩]
theorem R015N186 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false]] 11 [19,12,10,10,8,5,5,4,0,0,0] [2,3,1,1,2,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N186plans <;> decide +kernel
def R015N187plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(2, 8),(2, 9),(3, 4),(3, 5),(3, 6)],[],[(1, 7),(1, 6),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 8),(2, 9),(3, 4),(3, 5),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(2, 3),(2, 8),(3, 4),(3, 6),(5, 9)],[],[(1, 7),(1, 6),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 3),(2, 8),(3, 4),(3, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(2, 3),(2, 8),(3, 4),(3, 5),(6, 9)],[],[(1, 7),(1, 6),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 3),(2, 8),(3, 4),(3, 5),(6, 9)]⟩]
theorem R015N187 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false]] 11 [19,12,10,10,9,5,4,4,0,0,0] [2,3,1,1,1,0,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N187plans <;> decide +kernel
def R015N188plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 4),(1, 7),(2, 3),(2, 8),(3, 5),(3, 6),(6, 9)],[],[(1, 7),(1, 4),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 3),(2, 8),(3, 5),(3, 6),(6, 9)]⟩]
theorem R015N188 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false]] 11 [19,12,11,10,8,5,4,4,0,0,0] [2,3,0,1,2,0,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N188plans <;> decide +kernel
def R015N189plans : List Cert := [
]
theorem R015N189 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false]] 11 [19,12,11,10,9,4,4,4,0,0,0] [2,3,0,1,1,1,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N189plans <;> decide +kernel
def R015N190plans : List Cert := [
]
theorem R015N190 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [19,12,11,11,8,4,4,4,0,0,0] [2,3,0,0,2,1,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N190plans <;> decide +kernel
end EFLQuadHallTree
