module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B185
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R019N040plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 5),(2, 3),(2, 6),(2, 7),(3, 8),(3, 9)],[],[(2, 6),(2, 7),(0, 2),(0, 4),(0, 1),(0, 5),(1, 4),(1, 3),(1, 5),(2, 3),(3, 8),(3, 9)]⟩]
theorem R019N040 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [18,17,11,11,4,4,4,4,0,0,0] [3,3,0,0,1,1,1,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N040plans <;> decide +kernel
def R019N041plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(2, 3),(2, 8),(3, 4),(3, 5),(3, 9)],[],[(1, 6),(1, 7),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 3),(2, 8),(3, 4),(3, 5),(3, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(2, 3),(2, 4),(3, 5),(3, 8),(3, 9)],[],[(1, 6),(1, 7),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 3),(2, 4),(3, 5),(3, 8),(3, 9)]⟩]
theorem R019N041 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false]] 11 [19,16,10,10,5,5,4,4,0,0,0] [2,4,1,1,0,0,1,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N041plans <;> decide +kernel
def R019N042plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 4),(1, 6),(2, 3),(2, 7),(3, 5),(3, 8),(3, 9)],[],[(1, 6),(1, 4),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 3),(2, 7),(3, 5),(3, 8),(3, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 4),(1, 6),(2, 3),(2, 5),(3, 7),(3, 8),(3, 9)],[],[(1, 6),(1, 4),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 3),(2, 5),(3, 7),(3, 8),(3, 9)]⟩]
theorem R019N042 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false]] 11 [19,16,11,10,5,4,4,4,0,0,0] [2,4,0,1,0,1,1,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N042plans <;> decide +kernel
def R019N043plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(3, 7),(3, 8),(3, 9)],[],[(2, 6),(3, 7),(2, 3),(0, 2),(0, 4),(0, 1),(0, 5),(1, 2),(1, 4),(1, 5),(3, 8),(3, 9)]⟩]
theorem R019N043 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [19,16,11,11,4,4,4,4,0,0,0] [2,4,0,0,1,1,1,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N043plans <;> decide +kernel
def R019N044plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(2, 7),(2, 8),(3, 4),(3, 5),(3, 9)],[],[(1, 6),(2, 7),(1, 2),(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(2, 8),(3, 4),(3, 5),(3, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(2, 4),(2, 7),(3, 5),(3, 8),(3, 9)],[],[(1, 6),(2, 7),(1, 2),(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(2, 4),(3, 5),(3, 8),(3, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(2, 4),(2, 5),(3, 7),(3, 8),(3, 9)],[],[(1, 6),(3, 7),(1, 3),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 4),(2, 5),(3, 8),(3, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(2, 3),(2, 7),(3, 8),(3, 9),(4, 5)],[],[(1, 6),(2, 7),(1, 2),(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(2, 3),(3, 8),(3, 9),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(2, 3),(2, 7),(3, 4),(3, 8),(5, 9)],[],[(1, 6),(2, 7),(1, 2),(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(2, 3),(3, 4),(3, 8),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(2, 3),(2, 4),(3, 7),(3, 8),(5, 9)],[],[(1, 6),(3, 7),(1, 3),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 3),(2, 4),(3, 8),(5, 9)]⟩]
theorem R019N044 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false]] 11 [19,17,10,10,5,4,4,4,0,0,0] [2,3,1,1,0,1,1,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N044plans <;> decide +kernel
def R019N045plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(2, 6),(2, 7),(3, 5),(3, 8),(3, 9)],[],[(2, 6),(2, 7),(0, 2),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 4),(3, 5),(3, 8),(3, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(3, 7),(3, 8),(3, 9)],[],[(2, 6),(2, 5),(0, 2),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 4),(3, 7),(3, 8),(3, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(2, 3),(2, 6),(3, 7),(3, 8),(5, 9)],[],[(2, 6),(3, 7),(2, 3),(0, 2),(0, 4),(0, 1),(0, 5),(1, 2),(1, 3),(1, 4),(3, 8),(5, 9)]⟩]
theorem R019N045 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,17,11,10,4,4,4,4,0,0,0] [2,3,0,1,1,1,1,1,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N045plans <;> decide +kernel
theorem R019N034 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false]] 12 [9,9,8,5,5,2,2,2,2,0,0,0] [3,3,4,1,1,1,1,1,1,0,0,0] [4,4,4,2,2,1,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R019N035,R019N036,R019N037,R019N038,R019N039,R019N040,R019N041,R019N042,R019N043,R019N044,R019N045,True.intro⟩
def R019N047plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 6),(1, 7),(1, 8),(1, 9),(2, 3),(2, 4),(2, 5),(3, 4),(3, 5)],[],[(0, 6),(1, 7),(0, 1),(0, 2),(0, 3),(1, 8),(1, 9),(2, 3),(2, 4),(2, 5),(3, 4),(3, 5)]⟩]
theorem R019N047 : EFLQuadHall.Node [[true,true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false]] 11 [18,18,8,8,6,5,5,5,0,0,0] [3,3,2,2,0,0,0,0,0,0,0] [4,4,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R019N047plans <;> decide +kernel
end EFLQuadHallTree
