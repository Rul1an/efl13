module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B192
public import EFL13.QuadHallTree.B193
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R020N036plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 4),(1, 6),(2, 3),(2, 7),(3, 4),(3, 5),(3, 8)],[],[(1, 6),(1, 4),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 3),(2, 7),(3, 4),(3, 5),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 4),(1, 6),(2, 3),(2, 5),(3, 4),(3, 7),(3, 8)],[],[(1, 6),(1, 4),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 3),(2, 5),(3, 4),(3, 7),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 4),(1, 6),(2, 3),(2, 4),(3, 5),(3, 7),(3, 8)],[],[(1, 6),(1, 4),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 3),(2, 4),(3, 5),(3, 7),(3, 8)]⟩]
theorem R020N036 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false]] 11 [19,16,15,10,5,4,4,0,0,0,0] [2,4,1,1,0,1,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N036plans <;> decide +kernel
def R020N037plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(3, 4),(3, 7),(3, 8)],[],[(2, 6),(3, 7),(2, 3),(0, 2),(0, 4),(0, 1),(0, 5),(1, 2),(1, 4),(1, 5),(3, 4),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 4),(1, 5),(2, 3),(2, 4),(3, 6),(3, 7),(3, 8)],[],[(3, 6),(3, 7),(2, 3),(2, 4),(0, 2),(0, 4),(0, 1),(0, 5),(1, 2),(1, 4),(1, 5),(3, 8)]⟩]
theorem R020N037 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [19,16,15,11,4,4,4,0,0,0,0] [2,4,1,0,1,1,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N037plans <;> decide +kernel
def R020N038plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(2, 4),(2, 7),(3, 4),(3, 5),(3, 8)],[],[(1, 6),(2, 7),(1, 2),(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(2, 4),(3, 4),(3, 5),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(2, 4),(2, 5),(3, 4),(3, 7),(3, 8)],[],[(1, 6),(3, 7),(1, 3),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 4),(2, 5),(3, 4),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(2, 3),(2, 7),(3, 4),(3, 8),(4, 5)],[],[(1, 6),(2, 7),(1, 2),(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(2, 3),(3, 4),(3, 8),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(2, 3),(2, 4),(3, 7),(3, 8),(4, 5)],[],[(1, 6),(3, 7),(1, 3),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 3),(2, 4),(3, 8),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(2, 3),(2, 4),(3, 4),(3, 7),(5, 8)],[],[(1, 6),(3, 7),(1, 3),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 3),(2, 4),(3, 4),(5, 8)]⟩]
theorem R020N038 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false]] 11 [19,17,14,10,5,4,4,0,0,0,0] [2,3,2,1,0,1,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N038plans <;> decide +kernel
def R020N039plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 5),(2, 4),(2, 6),(3, 4),(3, 7),(3, 8)],[],[(2, 6),(2, 4),(0, 2),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 5),(3, 4),(3, 7),(3, 8)]⟩]
theorem R020N039 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [19,17,14,11,4,4,4,0,0,0,0] [2,3,2,0,1,1,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N039plans <;> decide +kernel
def R020N040plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(2, 6),(2, 7),(3, 4),(3, 5),(3, 8)],[],[(2, 6),(2, 7),(0, 2),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 4),(3, 4),(3, 5),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(3, 4),(3, 7),(3, 8)],[],[(2, 6),(2, 5),(0, 2),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 4),(3, 4),(3, 7),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(2, 4),(2, 6),(3, 5),(3, 7),(3, 8)],[],[(2, 6),(2, 4),(0, 2),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 4),(3, 5),(3, 7),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(2, 4),(2, 5),(3, 6),(3, 7),(3, 8)],[],[(3, 6),(3, 7),(1, 3),(1, 4),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 4),(2, 5),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(2, 3),(2, 6),(3, 7),(3, 8),(4, 5)],[],[(2, 6),(3, 7),(2, 3),(0, 2),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 4),(3, 8),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(2, 3),(2, 6),(3, 4),(3, 7),(5, 8)],[],[(2, 6),(3, 7),(2, 3),(0, 2),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 4),(3, 4),(5, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(3, 6),(3, 7),(5, 8)],[],[(3, 6),(3, 7),(1, 3),(1, 4),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 3),(2, 4),(5, 8)]⟩]
theorem R020N040 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,17,15,10,4,4,4,0,0,0,0] [2,3,1,1,1,1,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N040plans <;> decide +kernel
theorem R020N025 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false]] 12 [9,9,8,7,5,2,2,2,0,0,0,0] [3,3,4,2,1,1,1,1,0,0,0,0] [4,4,4,3,2,1,1,1,0,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R020N026,R020N027,R020N028,R020N029,R020N030,R020N031,R020N032,R020N033,R020N034,R020N035,R020N036,R020N037,R020N038,R020N039,R020N040,True.intro⟩
def R020N042plans : List Cert := [
]
theorem R020N042 : EFLQuadHall.Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false,false]] 11 [18,18,12,9,6,5,5,0,0,0,0] [3,3,3,1,0,0,0,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N042plans <;> decide +kernel
def R020N043plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 6),(1, 4),(1, 7),(1, 8),(2, 3),(2, 4),(2, 5),(3, 4),(3, 5)],[],[(0, 6),(1, 7),(0, 1),(0, 2),(0, 3),(1, 4),(1, 8),(2, 3),(2, 4),(2, 5),(3, 4),(3, 5)]⟩]
theorem R020N043 : EFLQuadHall.Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false,false]] 11 [18,18,13,8,6,5,5,0,0,0,0] [3,3,2,2,0,0,0,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N043plans <;> decide +kernel
end EFLQuadHallTree
