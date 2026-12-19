module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B148
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R015N143plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 5),(2, 9),(3, 5),(3, 6),(4, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 5),(2, 9),(3, 5),(3, 6),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 5),(2, 9),(3, 4),(3, 6),(5, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 5),(2, 9),(3, 4),(3, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(3, 5),(3, 6),(4, 9)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(3, 5),(3, 6),(4, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(3, 4),(3, 5),(6, 9)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(3, 4),(3, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 4),(2, 9),(3, 5),(3, 6),(5, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 4),(2, 9),(3, 5),(3, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 4),(2, 5),(3, 5),(3, 6),(6, 9)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 4),(2, 5),(3, 5),(3, 6),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 3),(2, 9),(3, 5),(4, 6),(5, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 9),(3, 5),(4, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 6),(4, 9),(5, 6)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 6),(4, 9),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 6),(4, 6),(5, 9)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 6),(4, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 6),(4, 5),(6, 9)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 6),(4, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 5),(4, 6),(6, 9)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 5),(4, 6),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 4),(5, 6),(6, 9)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 4),(5, 6),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(3, 5),(5, 6),(6, 9)],[],[(0, 7),(0, 8),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(3, 5),(5, 6),(6, 9)]⟩]
theorem R015N143 : EFLQuadHall.Node [[true,true,false,false,false,false,true,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,13,9,8,8,6,6,4,0,0,0] [2,2,1,2,2,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N143plans <;> decide +kernel
theorem R015N135 : EFLQuadHall.Node [[true,true,false,false,false,false,true,true,false,false,false,false]] 12 [9,9,6,4,4,4,3,3,2,0,0,0] [3,3,3,2,2,2,0,0,1,0,0,0] [4,4,3,2,2,2,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,true,true,false,false,false,true,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,true,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,true,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,true,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R015N136,R015N137,R015N138,R015N139,R015N140,R015N141,R015N142,R015N143,True.intro⟩
def R015N145plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 5),(1, 8),(1, 9),(2, 3),(2, 5),(2, 6),(3, 4),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 5),(1, 8),(1, 9),(2, 3),(2, 5),(2, 6),(3, 4),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 5),(1, 8),(1, 9),(2, 3),(2, 4),(2, 6),(3, 5),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 5),(1, 8),(1, 9),(2, 3),(2, 4),(2, 6),(3, 5),(3, 6)]⟩]
theorem R015N145 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[false,false,false,true,false,false,true,true,false,false,false]] 11 [18,12,10,9,8,6,5,5,0,0,0] [3,3,1,1,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N145plans <;> decide +kernel
def R015N146plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 5),(1, 6),(1, 8),(2, 3),(2, 5),(2, 9),(3, 4),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 5),(1, 6),(1, 8),(2, 3),(2, 5),(2, 9),(3, 4),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 5),(1, 6),(1, 8),(2, 3),(2, 4),(2, 9),(3, 5),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 5),(1, 6),(1, 8),(2, 3),(2, 4),(2, 9),(3, 5),(3, 6)]⟩]
theorem R015N146 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[false,false,false,true,true,false,true,false,false,false,false]] 11 [18,12,10,9,9,6,5,4,0,0,0] [3,3,1,1,1,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N146plans <;> decide +kernel
def R015N147plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 4),(1, 8),(1, 9),(2, 3),(2, 5),(2, 6),(3, 5),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 4),(1, 8),(1, 9),(2, 3),(2, 5),(2, 6),(3, 5),(3, 6)]⟩]
theorem R015N147 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[false,false,true,false,false,false,true,true,false,false,false]] 11 [18,12,11,8,8,6,5,5,0,0,0] [3,3,0,2,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N147plans <;> decide +kernel
def R015N148plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 4),(1, 5),(1, 8),(2, 3),(2, 6),(2, 9),(3, 5),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 4),(1, 5),(1, 8),(2, 3),(2, 6),(2, 9),(3, 5),(3, 6)]⟩]
theorem R015N148 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[false,false,true,true,false,false,true,false,false,false,false]] 11 [18,12,11,9,8,6,5,4,0,0,0] [3,3,0,1,2,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N148plans <;> decide +kernel
def R015N149plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 4),(1, 5),(1, 6),(2, 3),(2, 8),(2, 9),(3, 5),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 4),(1, 5),(1, 6),(2, 3),(2, 8),(2, 9),(3, 5),(3, 6)]⟩]
theorem R015N149 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false]] 11 [18,12,11,9,9,6,4,4,0,0,0] [3,3,0,1,1,0,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N149plans <;> decide +kernel
def R015N150plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 3),(1, 8),(1, 9),(2, 4),(2, 5),(2, 6),(3, 5),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 3),(1, 8),(1, 9),(2, 4),(2, 5),(2, 6),(3, 5),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 3),(1, 8),(1, 9),(2, 3),(2, 5),(2, 6),(3, 5),(4, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 3),(1, 8),(1, 9),(2, 3),(2, 5),(2, 6),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 3),(1, 8),(1, 9),(2, 3),(2, 5),(2, 6),(3, 4),(5, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 3),(1, 8),(1, 9),(2, 3),(2, 5),(2, 6),(3, 4),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 3),(1, 8),(1, 9),(2, 3),(2, 4),(2, 5),(3, 6),(5, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 3),(1, 8),(1, 9),(2, 3),(2, 4),(2, 5),(3, 6),(5, 6)]⟩]
theorem R015N150 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[false,true,false,false,false,false,true,true,false,false,false]] 11 [18,13,10,8,8,6,5,5,0,0,0] [3,2,1,2,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N150plans <;> decide +kernel
end EFLQuadHallTree
