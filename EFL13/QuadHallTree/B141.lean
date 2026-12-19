module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B140
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R015N079plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 4),(1, 5),(2, 4),(2, 6),(2, 9),(3, 5),(3, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 4),(1, 2),(1, 5),(2, 4),(2, 6),(2, 9),(3, 5),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(2, 9),(3, 6),(4, 5)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 4),(1, 2),(1, 5),(2, 3),(2, 6),(2, 9),(3, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(2, 9),(3, 4),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 4),(1, 2),(1, 5),(2, 3),(2, 6),(2, 9),(3, 4),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 4),(1, 5),(2, 3),(2, 4),(2, 9),(3, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 4),(1, 2),(1, 5),(2, 3),(2, 4),(2, 9),(3, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 4),(1, 5),(2, 3),(2, 4),(2, 6),(3, 6),(5, 9)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 4),(1, 2),(1, 5),(2, 3),(2, 4),(2, 6),(3, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 4),(1, 5),(2, 3),(2, 4),(2, 6),(3, 5),(6, 9)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 4),(1, 2),(1, 5),(2, 3),(2, 4),(2, 6),(3, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 6),(6, 9)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 4),(1, 2),(1, 5),(2, 3),(2, 4),(2, 5),(3, 6),(6, 9)]⟩]
theorem R015N079 : EFLQuadHall.Node [[true,false,true,false,false,false,true,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [17,14,9,9,8,6,6,4,0,0,0] [3,2,1,1,2,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N079plans <;> decide +kernel
def R015N080plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 3),(1, 9),(2, 4),(2, 5),(2, 6),(3, 4),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 2),(1, 9),(2, 4),(2, 5),(2, 6),(3, 4),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 3),(1, 9),(2, 3),(2, 4),(2, 5),(4, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 2),(1, 9),(2, 3),(2, 4),(2, 5),(4, 6),(5, 6)]⟩]
theorem R015N080 : EFLQuadHall.Node [[true,false,true,false,false,false,true,true,false,false,false,false],[true,true,false,false,false,false,false,true,false,false,false]] 11 [17,15,8,8,8,6,6,5,0,0,0] [3,1,2,2,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N080plans <;> decide +kernel
def R015N081plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(2, 9),(3, 5),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 5),(2, 6),(2, 9),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(2, 9),(3, 4),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 5),(2, 6),(2, 9),(3, 4),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 4),(2, 5),(2, 9),(3, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 4),(2, 5),(2, 9),(3, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 4),(2, 5),(2, 6),(3, 5),(6, 9)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 4),(2, 5),(2, 6),(3, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(2, 9),(4, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 3),(2, 5),(2, 9),(4, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(2, 6),(4, 9),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 3),(2, 5),(2, 6),(4, 9),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(2, 6),(4, 5),(6, 9)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 3),(2, 5),(2, 6),(4, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(2, 5),(5, 6),(6, 9)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 2),(1, 4),(2, 3),(2, 4),(2, 5),(5, 6),(6, 9)]⟩]
theorem R015N081 : EFLQuadHall.Node [[true,false,true,false,false,false,true,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [17,15,9,8,8,6,6,4,0,0,0] [3,1,1,2,2,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N081plans <;> decide +kernel
theorem R015N073 : EFLQuadHall.Node [[true,false,true,false,false,false,true,true,false,false,false,false]] 12 [9,8,7,4,4,4,3,3,2,0,0,0] [3,4,2,2,2,2,0,0,1,0,0,0] [4,4,3,2,2,2,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,true,true,false,false,false,true,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,true,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,true,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,true,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R015N074,R015N075,R015N076,R015N077,R015N078,R015N079,R015N080,R015N081,True.intro⟩
def R015N083plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 5),(1, 8),(1, 9),(2, 3),(2, 4),(2, 5),(2, 6),(3, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 5),(1, 8),(1, 9),(2, 3),(2, 4),(2, 5),(2, 6),(3, 6)]⟩]
theorem R015N083 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[false,false,false,true,false,false,true,true,false,false,false]] 11 [16,14,10,9,8,6,5,5,0,0,0] [4,2,1,1,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N083plans <;> decide +kernel
def R015N084plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 5),(1, 6),(1, 8),(2, 3),(2, 5),(2, 6),(2, 9),(3, 4)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 5),(1, 6),(1, 8),(2, 3),(2, 5),(2, 6),(2, 9),(3, 4)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 5),(1, 6),(1, 8),(2, 3),(2, 4),(2, 5),(2, 9),(3, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 5),(1, 6),(1, 8),(2, 3),(2, 4),(2, 5),(2, 9),(3, 6)]⟩]
theorem R015N084 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[false,false,false,true,true,false,true,false,false,false,false]] 11 [16,14,10,9,9,6,5,4,0,0,0] [4,2,1,1,1,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N084plans <;> decide +kernel
def R015N085plans : List Cert := [
]
theorem R015N085 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[false,false,true,false,false,false,true,true,false,false,false]] 11 [16,14,11,8,8,6,5,5,0,0,0] [4,2,0,2,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N085plans <;> decide +kernel
def R015N086plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 4),(1, 5),(1, 8),(2, 3),(2, 5),(2, 6),(2, 9),(3, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 4),(1, 5),(1, 8),(2, 3),(2, 5),(2, 6),(2, 9),(3, 6)]⟩]
theorem R015N086 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[false,false,true,true,false,false,true,false,false,false,false]] 11 [16,14,11,9,8,6,5,4,0,0,0] [4,2,0,1,2,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N086plans <;> decide +kernel
end EFLQuadHallTree
