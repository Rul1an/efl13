module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R015N104plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 4),(2, 6),(2, 8),(3, 6),(5, 9)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 4),(2, 6),(2, 8),(3, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 4),(2, 6),(2, 8),(3, 5),(6, 9)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 4),(2, 6),(2, 8),(3, 5),(6, 9)]⟩]
theorem R015N104 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false]] 10 [30,21,18,17,12,9,8,0,0,0] [1,0,1,1,0,0,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N104plans <;> decide +kernel
def R015N105plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 4),(2, 5),(2, 8),(3, 6),(6, 9)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 4),(2, 5),(2, 8),(3, 6),(6, 9)]⟩]
theorem R015N105 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false]] 10 [30,21,19,16,12,9,8,0,0,0] [1,0,0,2,0,0,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N105plans <;> decide +kernel
def R015N106plans : List Cert := [
]
theorem R015N106 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false]] 10 [30,21,19,17,12,8,8,0,0,0] [1,0,0,1,0,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N106plans <;> decide +kernel
def R015N107plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 8),(2, 9),(4, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 3),(2, 8),(2, 9),(4, 6),(5, 6)]⟩]
theorem R015N107 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false]] 10 [31,20,18,16,12,9,9,0,0,0] [0,1,1,2,0,0,0,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N107plans <;> decide +kernel
def R015N108plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 6),(2, 8),(4, 9),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 3),(2, 6),(2, 8),(4, 9),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 6),(2, 8),(4, 6),(5, 9)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 3),(2, 6),(2, 8),(4, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 6),(2, 8),(4, 5),(6, 9)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 3),(2, 6),(2, 8),(4, 5),(6, 9)]⟩]
theorem R015N108 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false]] 10 [31,20,18,17,12,9,8,0,0,0] [0,1,1,1,0,0,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N108plans <;> decide +kernel
def R015N109plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 5),(2, 8),(4, 6),(6, 9)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 3),(2, 5),(2, 8),(4, 6),(6, 9)]⟩]
theorem R015N109 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false]] 10 [31,20,19,16,12,9,8,0,0,0] [0,1,0,2,0,0,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N109plans <;> decide +kernel
def R015N110plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 5),(2, 6),(4, 8),(6, 9)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 3),(2, 5),(2, 6),(4, 8),(6, 9)]⟩]
theorem R015N110 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] 10 [31,20,19,17,12,8,8,0,0,0] [0,1,0,1,0,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N110plans <;> decide +kernel
def R015N111plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(2, 8),(5, 6),(6, 9)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 3),(2, 4),(2, 8),(5, 6),(6, 9)]⟩]
theorem R015N111 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false]] 10 [31,21,18,16,12,9,8,0,0,0] [0,0,1,2,0,0,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N111plans <;> decide +kernel
end EFLQuadHallTree
