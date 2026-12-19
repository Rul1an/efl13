module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B118
public import EFL13.QuadHallTree.B119
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R014N045plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 5),(2, 9),(2, 10),(4, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 5),(2, 9),(2, 10),(4, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(2, 9),(4, 10),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 5),(2, 6),(2, 9),(4, 10),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(2, 9),(4, 5),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 5),(2, 6),(2, 9),(4, 5),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 4),(2, 5),(2, 9),(5, 6),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 4),(2, 5),(2, 9),(5, 6),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 4),(2, 5),(2, 6),(5, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 4),(2, 5),(2, 6),(5, 9),(6, 10)]⟩]
theorem R014N045 : EFLQuadHall.Node [[true,false,true,false,false,false,true,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [17,11,9,8,8,6,6,4,4,0,0] [3,0,1,2,2,0,0,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N045plans <;> decide +kernel
theorem R014N034 : EFLQuadHall.Node [[true,false,true,false,false,false,true,true,false,false,false,false]] 12 [9,8,5,4,4,4,3,3,2,2,0,0] [3,4,1,2,2,2,0,0,1,1,0,0] [4,4,2,2,2,2,1,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,true,false,false,false,false,true,true,false,false],[false,false,true,true,false,false,false,true,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,false,false,true,true,false,false],[false,true,true,false,false,false,false,true,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,true,true,false,false],[true,false,true,false,false,false,false,true,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,true,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R014N035,R014N036,R014N037,R014N038,R014N039,R014N040,R014N041,R014N042,R014N043,R014N044,R014N045,True.intro⟩
def R014N047plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 8),(1, 9),(1, 10),(2, 3),(2, 4),(2, 5),(2, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 8),(1, 9),(1, 10),(2, 3),(2, 4),(2, 5),(2, 6),(5, 6)]⟩]
theorem R014N047 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[false,false,false,false,false,false,true,true,true,false,false]] 11 [16,10,10,8,8,6,5,5,5,0,0] [4,1,1,2,2,0,0,0,0,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N047plans <;> decide +kernel
def R014N048plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 5),(1, 8),(1, 9),(2, 3),(2, 5),(2, 6),(2, 10),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 5),(1, 8),(1, 9),(2, 3),(2, 5),(2, 6),(2, 10),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 5),(1, 8),(1, 9),(2, 3),(2, 4),(2, 6),(2, 10),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 5),(1, 8),(1, 9),(2, 3),(2, 4),(2, 6),(2, 10),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 5),(1, 8),(1, 9),(2, 3),(2, 4),(2, 5),(2, 6),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 5),(1, 8),(1, 9),(2, 3),(2, 4),(2, 5),(2, 6),(6, 10)]⟩]
theorem R014N048 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[false,false,false,true,false,false,true,true,false,false,false]] 11 [16,10,10,9,8,6,5,5,4,0,0] [4,1,1,1,2,0,0,0,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N048plans <;> decide +kernel
def R014N049plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 5),(1, 6),(1, 8),(2, 5),(2, 6),(2, 9),(2, 10),(3, 4)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 5),(1, 6),(1, 8),(2, 5),(2, 6),(2, 9),(2, 10),(3, 4)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 5),(1, 6),(1, 8),(2, 3),(2, 5),(2, 9),(2, 10),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 5),(1, 6),(1, 8),(2, 3),(2, 5),(2, 9),(2, 10),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 5),(1, 6),(1, 8),(2, 3),(2, 5),(2, 6),(2, 9),(4, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 5),(1, 6),(1, 8),(2, 3),(2, 5),(2, 6),(2, 9),(4, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 5),(1, 6),(1, 8),(2, 3),(2, 4),(2, 9),(2, 10),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 5),(1, 6),(1, 8),(2, 3),(2, 4),(2, 9),(2, 10),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 5),(1, 6),(1, 8),(2, 3),(2, 4),(2, 5),(2, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 5),(1, 6),(1, 8),(2, 3),(2, 4),(2, 5),(2, 9),(6, 10)]⟩]
theorem R014N049 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[false,false,false,true,true,false,true,false,false,false,false]] 11 [16,10,10,9,9,6,5,4,4,0,0] [4,1,1,1,1,0,0,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N049plans <;> decide +kernel
def R014N050plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 3),(1, 8),(1, 9),(2, 4),(2, 5),(2, 6),(2, 10),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 8),(1, 9),(2, 4),(2, 5),(2, 6),(2, 10),(5, 6)]⟩]
theorem R014N050 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[false,true,false,false,false,false,true,true,false,false,false]] 11 [16,11,10,8,8,6,5,5,4,0,0] [4,0,1,2,2,0,0,0,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N050plans <;> decide +kernel
def R014N051plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 3),(1, 5),(1, 8),(2, 5),(2, 6),(2, 9),(2, 10),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 8),(2, 5),(2, 6),(2, 9),(2, 10),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 3),(1, 5),(1, 8),(2, 4),(2, 6),(2, 9),(2, 10),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 8),(2, 4),(2, 6),(2, 9),(2, 10),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 3),(1, 5),(1, 8),(2, 4),(2, 5),(2, 6),(2, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 8),(2, 4),(2, 5),(2, 6),(2, 9),(6, 10)]⟩]
theorem R014N051 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[false,true,false,true,false,false,true,false,false,false,false]] 11 [16,11,10,9,8,6,5,4,4,0,0] [4,0,1,1,2,0,0,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N051plans <;> decide +kernel
def R014N052plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 3),(1, 5),(1, 6),(2, 5),(2, 8),(2, 9),(2, 10),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 6),(2, 5),(2, 8),(2, 9),(2, 10),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 3),(1, 5),(1, 6),(2, 5),(2, 6),(2, 8),(2, 9),(4, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 6),(2, 5),(2, 6),(2, 8),(2, 9),(4, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 3),(1, 5),(1, 6),(2, 4),(2, 8),(2, 9),(2, 10),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 6),(2, 4),(2, 8),(2, 9),(2, 10),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 3),(1, 5),(1, 6),(2, 4),(2, 5),(2, 8),(2, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 5),(1, 6),(2, 4),(2, 5),(2, 8),(2, 9),(6, 10)]⟩]
theorem R014N052 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false]] 11 [16,11,10,9,9,6,4,4,4,0,0] [4,0,1,1,1,0,1,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N052plans <;> decide +kernel
end EFLQuadHallTree
