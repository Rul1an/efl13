module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B136
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R015N047plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 6),(2, 3),(2, 5),(2, 9),(3, 4),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 5),(1, 2),(1, 6),(2, 3),(2, 5),(2, 9),(3, 4),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 6),(2, 3),(2, 4),(2, 9),(3, 5),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 5),(1, 2),(1, 6),(2, 3),(2, 4),(2, 9),(3, 5),(3, 6)]⟩]
theorem R015N047 : EFLQuadHall.Node [[true,false,false,true,false,false,true,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [17,12,10,9,9,6,6,4,0,0,0] [3,3,1,1,1,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N047plans <;> decide +kernel
def R015N048plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 4),(1, 9),(2, 3),(2, 5),(2, 6),(3, 5),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 4),(1, 2),(1, 9),(2, 3),(2, 5),(2, 6),(3, 5),(3, 6)]⟩]
theorem R015N048 : EFLQuadHall.Node [[true,false,false,true,false,false,true,true,false,false,false,false],[true,false,true,false,false,false,false,true,false,false,false]] 11 [17,12,11,8,8,6,6,5,0,0,0] [3,3,0,2,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N048plans <;> decide +kernel
def R015N049plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(2, 9),(3, 5),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 4),(1, 2),(1, 5),(2, 3),(2, 6),(2, 9),(3, 5),(3, 6)]⟩]
theorem R015N049 : EFLQuadHall.Node [[true,false,false,true,false,false,true,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [17,12,11,9,8,6,6,4,0,0,0] [3,3,0,1,2,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N049plans <;> decide +kernel
def R015N050plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 9),(2, 4),(2, 5),(2, 6),(3, 5),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 2),(1, 9),(2, 4),(2, 5),(2, 6),(3, 5),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 9),(2, 3),(2, 5),(2, 6),(3, 5),(4, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 2),(1, 9),(2, 3),(2, 5),(2, 6),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 9),(2, 3),(2, 5),(2, 6),(3, 4),(5, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 2),(1, 9),(2, 3),(2, 5),(2, 6),(3, 4),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 9),(2, 3),(2, 4),(2, 5),(3, 6),(5, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 2),(1, 9),(2, 3),(2, 4),(2, 5),(3, 6),(5, 6)]⟩]
theorem R015N050 : EFLQuadHall.Node [[true,false,false,true,false,false,true,true,false,false,false,false],[true,true,false,false,false,false,false,true,false,false,false]] 11 [17,13,10,8,8,6,6,5,0,0,0] [3,2,1,2,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N050plans <;> decide +kernel
def R015N051plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(2, 5),(2, 6),(2, 9),(3, 4),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 2),(1, 5),(2, 5),(2, 6),(2, 9),(3, 4),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(2, 4),(2, 6),(2, 9),(3, 5),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 2),(1, 5),(2, 4),(2, 6),(2, 9),(3, 5),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(2, 3),(2, 6),(2, 9),(3, 6),(4, 5)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 2),(1, 5),(2, 3),(2, 6),(2, 9),(3, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(2, 3),(2, 6),(2, 9),(3, 5),(4, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 2),(1, 5),(2, 3),(2, 6),(2, 9),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(2, 3),(2, 6),(2, 9),(3, 4),(5, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 2),(1, 5),(2, 3),(2, 6),(2, 9),(3, 4),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(2, 3),(2, 5),(2, 9),(3, 6),(4, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 2),(1, 5),(2, 3),(2, 5),(2, 9),(3, 6),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(2, 3),(2, 5),(2, 6),(3, 6),(4, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 2),(1, 5),(2, 3),(2, 5),(2, 6),(3, 6),(4, 9)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(2, 3),(2, 5),(2, 6),(3, 4),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 2),(1, 5),(2, 3),(2, 5),(2, 6),(3, 4),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(2, 9),(3, 6),(5, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 2),(1, 5),(2, 3),(2, 4),(2, 9),(3, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(2, 6),(3, 6),(5, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 2),(1, 5),(2, 3),(2, 4),(2, 6),(3, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(2, 6),(3, 5),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 2),(1, 5),(2, 3),(2, 4),(2, 6),(3, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(2, 5),(3, 6),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 2),(1, 5),(2, 3),(2, 4),(2, 5),(3, 6),(6, 9)]⟩]
theorem R015N051 : EFLQuadHall.Node [[true,false,false,true,false,false,true,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [17,13,10,9,8,6,6,4,0,0,0] [3,2,1,1,2,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N051plans <;> decide +kernel
def R015N052plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(2, 9),(3, 5),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 5),(2, 6),(2, 9),(3, 5),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(2, 9),(3, 6),(5, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 3),(2, 5),(2, 9),(3, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(2, 6),(3, 5),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 3),(2, 5),(2, 6),(3, 5),(6, 9)]⟩]
theorem R015N052 : EFLQuadHall.Node [[true,false,false,true,false,false,true,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [17,13,11,8,8,6,6,4,0,0,0] [3,2,0,2,2,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N052plans <;> decide +kernel
theorem R015N038 : EFLQuadHall.Node [[true,false,false,true,false,false,true,true,false,false,false,false]] 12 [9,8,6,5,4,4,3,3,2,0,0,0] [3,4,3,1,2,2,0,0,1,0,0,0] [4,4,3,2,2,2,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,true,false,false,true,false,false,false],[false,false,true,true,false,false,false,true,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,true,false,true,false,false,false,true,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,true,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,true,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,true,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,true,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R015N039,R015N040,R015N041,R015N042,R015N043,R015N044,R015N045,R015N046,R015N047,R015N048,R015N049,R015N050,R015N051,R015N052,True.intro⟩
def R015N054plans : List Cert := [
]
theorem R015N054 : EFLQuadHall.Node [[true,false,false,true,true,false,true,false,false,false,false,false],[false,false,false,false,true,false,true,true,false,false,false]] 11 [16,12,10,10,9,6,5,5,0,0,0] [4,3,1,1,1,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N054plans <;> decide +kernel
end EFLQuadHallTree
