module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B145
public import EFL13.QuadHallTree.B146
public import EFL13.QuadHallTree.B147
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R015N115 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false]] 12 [9,8,7,5,5,4,2,2,2,0,0,0] [3,4,2,1,1,2,1,1,1,0,0,0] [4,4,3,2,2,2,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[false,false,true,false,false,true,true,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R015N116,R015N117,R015N118,R015N119,R015N120,R015N121,R015N122,R015N123,R015N124,R015N125,R015N126,R015N127,R015N128,R015N129,R015N130,R015N131,R015N132,R015N133,R015N134,True.intro⟩
def R015N136plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 4),(1, 5),(1, 9),(2, 3),(2, 4),(2, 6),(3, 5),(3, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 4),(1, 5),(1, 9),(2, 3),(2, 4),(2, 6),(3, 5),(3, 6)]⟩]
theorem R015N136 : EFLQuadHall.Node [[true,true,false,false,false,false,true,true,false,false,false,false],[false,false,true,true,false,false,false,true,false,false,false]] 11 [18,12,9,9,8,6,6,5,0,0,0] [3,3,1,1,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N136plans <;> decide +kernel
def R015N137plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 4),(1, 5),(1, 6),(2, 3),(2, 4),(2, 9),(3, 5),(3, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 4),(1, 5),(1, 6),(2, 3),(2, 4),(2, 9),(3, 5),(3, 6)]⟩]
theorem R015N137 : EFLQuadHall.Node [[true,true,false,false,false,false,true,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false]] 11 [18,12,9,9,9,6,6,4,0,0,0] [3,3,1,1,1,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N137plans <;> decide +kernel
def R015N138plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 3),(1, 4),(1, 9),(2, 4),(2, 5),(2, 6),(3, 5),(3, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 3),(1, 4),(1, 9),(2, 4),(2, 5),(2, 6),(3, 5),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 3),(1, 4),(1, 9),(2, 3),(2, 5),(2, 6),(3, 5),(4, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 3),(1, 4),(1, 9),(2, 3),(2, 5),(2, 6),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 3),(1, 4),(1, 9),(2, 3),(2, 5),(2, 6),(3, 4),(5, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 3),(1, 4),(1, 9),(2, 3),(2, 5),(2, 6),(3, 4),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 3),(1, 4),(1, 9),(2, 3),(2, 4),(2, 5),(3, 6),(5, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 3),(1, 4),(1, 9),(2, 3),(2, 4),(2, 5),(3, 6),(5, 6)]⟩]
theorem R015N138 : EFLQuadHall.Node [[true,true,false,false,false,false,true,true,false,false,false,false],[false,true,true,false,false,false,false,true,false,false,false]] 11 [18,13,9,8,8,6,6,5,0,0,0] [3,2,1,2,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N138plans <;> decide +kernel
def R015N139plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 3),(1, 4),(1, 5),(2, 4),(2, 6),(2, 9),(3, 5),(3, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 3),(1, 4),(1, 5),(2, 4),(2, 6),(2, 9),(3, 5),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 3),(1, 4),(1, 5),(2, 3),(2, 6),(2, 9),(3, 6),(4, 5)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 3),(1, 4),(1, 5),(2, 3),(2, 6),(2, 9),(3, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 3),(1, 4),(1, 5),(2, 3),(2, 6),(2, 9),(3, 4),(5, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 3),(1, 4),(1, 5),(2, 3),(2, 6),(2, 9),(3, 4),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 9),(3, 6),(5, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 9),(3, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 6),(3, 6),(5, 9)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 6),(3, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 6),(3, 5),(6, 9)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 6),(3, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 6),(6, 9)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 6),(6, 9)]⟩]
theorem R015N139 : EFLQuadHall.Node [[true,true,false,false,false,false,true,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [18,13,9,9,8,6,6,4,0,0,0] [3,2,1,1,2,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N139plans <;> decide +kernel
def R015N140plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 4),(1, 9),(2, 5),(2, 6),(3, 4),(3, 5),(3, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 4),(1, 9),(2, 5),(2, 6),(3, 4),(3, 5),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 4),(1, 9),(2, 3),(2, 5),(3, 5),(3, 6),(4, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 4),(1, 9),(2, 3),(2, 5),(3, 5),(3, 6),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 4),(1, 9),(2, 3),(2, 5),(3, 4),(3, 6),(5, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 4),(1, 9),(2, 3),(2, 5),(3, 4),(3, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 4),(1, 9),(2, 3),(2, 4),(3, 5),(3, 6),(5, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 4),(1, 9),(2, 3),(2, 4),(3, 5),(3, 6),(5, 6)]⟩]
theorem R015N140 : EFLQuadHall.Node [[true,true,false,false,false,false,true,true,false,false,false,false],[true,false,true,false,false,false,false,true,false,false,false]] 11 [19,12,9,8,8,6,6,5,0,0,0] [2,3,1,2,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N140plans <;> decide +kernel
def R015N141plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 4),(1, 5),(2, 6),(2, 9),(3, 4),(3, 5),(3, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 6),(2, 9),(3, 4),(3, 5),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 4),(1, 5),(2, 3),(2, 9),(3, 4),(3, 6),(5, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 3),(2, 9),(3, 4),(3, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(3, 4),(3, 6),(5, 9)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(3, 4),(3, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(3, 4),(3, 5),(6, 9)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 3),(2, 6),(3, 4),(3, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 4),(1, 5),(2, 3),(2, 4),(3, 5),(3, 6),(6, 9)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 3),(2, 4),(3, 5),(3, 6),(6, 9)]⟩]
theorem R015N141 : EFLQuadHall.Node [[true,true,false,false,false,false,true,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [19,12,9,9,8,6,6,4,0,0,0] [2,3,1,1,2,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N141plans <;> decide +kernel
def R015N142plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 3),(1, 9),(2, 4),(2, 5),(3, 4),(3, 6),(5, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 3),(1, 9),(2, 4),(2, 5),(3, 4),(3, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 3),(1, 9),(2, 3),(2, 4),(3, 5),(4, 6),(5, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 3),(1, 9),(2, 3),(2, 4),(3, 5),(4, 6),(5, 6)]⟩]
theorem R015N142 : EFLQuadHall.Node [[true,true,false,false,false,false,true,true,false,false,false,false],[true,true,false,false,false,false,false,true,false,false,false]] 11 [19,13,8,8,8,6,6,5,0,0,0] [2,2,2,2,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N142plans <;> decide +kernel
end EFLQuadHallTree
