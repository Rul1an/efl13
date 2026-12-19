module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R015N159plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 4),(1, 5),(2, 3),(2, 8),(3, 5),(3, 6),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 3),(2, 8),(3, 5),(3, 6),(6, 9)]⟩]
theorem R015N159 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [19,12,11,9,8,6,4,4,0,0,0] [2,3,0,1,2,0,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N159plans <;> decide +kernel
def R015N160plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 8),(2, 5),(2, 9),(3, 5),(3, 6),(4, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 5),(2, 9),(3, 5),(3, 6),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 8),(2, 5),(2, 9),(3, 4),(3, 6),(5, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 5),(2, 9),(3, 4),(3, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 8),(2, 5),(2, 6),(3, 5),(3, 6),(4, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 5),(2, 6),(3, 5),(3, 6),(4, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 8),(2, 5),(2, 6),(3, 4),(3, 5),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 5),(2, 6),(3, 4),(3, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 8),(2, 4),(2, 9),(3, 5),(3, 6),(5, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 4),(2, 9),(3, 5),(3, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 8),(2, 4),(2, 5),(3, 5),(3, 6),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 4),(2, 5),(3, 5),(3, 6),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 8),(2, 3),(2, 9),(3, 5),(4, 6),(5, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 3),(2, 9),(3, 5),(4, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 8),(2, 3),(2, 5),(3, 6),(4, 9),(5, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 3),(2, 5),(3, 6),(4, 9),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 8),(2, 3),(2, 5),(3, 6),(4, 6),(5, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 3),(2, 5),(3, 6),(4, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 8),(2, 3),(2, 5),(3, 6),(4, 5),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 3),(2, 5),(3, 6),(4, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 8),(2, 3),(2, 5),(3, 5),(4, 6),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 3),(2, 5),(3, 5),(4, 6),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 8),(2, 3),(2, 5),(3, 4),(5, 6),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 3),(2, 5),(3, 4),(5, 6),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 8),(2, 3),(2, 4),(3, 5),(5, 6),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 8),(2, 3),(2, 4),(3, 5),(5, 6),(6, 9)]⟩]
theorem R015N160 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false]] 11 [19,13,10,8,8,6,5,4,0,0,0] [2,2,1,2,2,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N160plans <;> decide +kernel
def R015N162plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 8),(2, 9),(3, 5),(3, 6),(4, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 8),(2, 9),(3, 5),(3, 6),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 8),(2, 9),(3, 4),(3, 6),(5, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 8),(2, 9),(3, 4),(3, 6),(5, 6)]⟩]
theorem R015N162 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,false,true,true,false,false,false]] 10 [26,20,18,16,12,9,9,0,0,0] [2,1,1,2,0,0,0,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N162plans <;> decide +kernel
def R015N163plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 6),(2, 8),(3, 5),(3, 6),(4, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 6),(2, 8),(3, 5),(3, 6),(4, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 6),(2, 8),(3, 4),(3, 6),(5, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 6),(2, 8),(3, 4),(3, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 6),(2, 8),(3, 4),(3, 5),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 6),(2, 8),(3, 4),(3, 5),(6, 9)]⟩]
theorem R015N163 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,false,true,false,false,false,false]] 10 [26,20,18,17,12,9,8,0,0,0] [2,1,1,1,0,0,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N163plans <;> decide +kernel
def R015N164plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 5),(2, 8),(3, 4),(3, 6),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 5),(2, 8),(3, 4),(3, 6),(6, 9)]⟩]
theorem R015N164 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,false,true,false,false,false,false]] 10 [26,20,19,16,12,9,8,0,0,0] [2,1,0,2,0,0,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N164plans <;> decide +kernel
def R015N165plans : List Cert := [
]
theorem R015N165 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [26,20,19,17,12,8,8,0,0,0] [2,1,0,1,0,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N165plans <;> decide +kernel
def R015N166plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 4),(2, 8),(3, 5),(3, 6),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 4),(2, 8),(3, 5),(3, 6),(6, 9)]⟩]
theorem R015N166 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false]] 10 [26,21,18,16,12,9,8,0,0,0] [2,0,1,2,0,0,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N166plans <;> decide +kernel
def R015N167plans : List Cert := [
]
theorem R015N167 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [26,21,18,17,12,8,8,0,0,0] [2,0,1,1,0,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N167plans <;> decide +kernel
end EFLQuadHallTree
