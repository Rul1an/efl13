module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R015N216plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 5),(2, 8),(2, 9),(3, 6),(4, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 5),(2, 8),(2, 9),(3, 6),(4, 6)]⟩]
theorem R015N216 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false]] 10 [30,20,19,16,10,9,9,0,0,0] [1,1,0,2,0,0,0,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N216plans <;> decide +kernel
def R015N217plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 5),(2, 6),(2, 8),(3, 6),(4, 9)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 5),(2, 6),(2, 8),(3, 6),(4, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 5),(2, 6),(2, 8),(3, 4),(6, 9)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 5),(2, 6),(2, 8),(3, 4),(6, 9)]⟩]
theorem R015N217 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false]] 10 [30,20,19,17,10,9,8,0,0,0] [1,1,0,1,0,0,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N217plans <;> decide +kernel
def R015N218plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 4),(2, 8),(2, 9),(3, 6),(5, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 4),(2, 8),(2, 9),(3, 6),(5, 6)]⟩]
theorem R015N218 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false]] 10 [30,21,18,16,10,9,9,0,0,0] [1,0,1,2,0,0,0,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N218plans <;> decide +kernel
def R015N219plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 4),(2, 6),(2, 8),(3, 6),(5, 9)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 4),(2, 6),(2, 8),(3, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 4),(2, 6),(2, 8),(3, 5),(6, 9)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 4),(2, 6),(2, 8),(3, 5),(6, 9)]⟩]
theorem R015N219 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false]] 10 [30,21,18,17,10,9,8,0,0,0] [1,0,1,1,0,0,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N219plans <;> decide +kernel
def R015N220plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 4),(2, 5),(2, 8),(3, 6),(6, 9)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 4),(2, 5),(2, 8),(3, 6),(6, 9)]⟩]
theorem R015N220 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false]] 10 [30,21,19,16,10,9,8,0,0,0] [1,0,0,2,0,0,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N220plans <;> decide +kernel
def R015N221plans : List Cert := [
]
theorem R015N221 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false]] 10 [30,21,19,17,10,8,8,0,0,0] [1,0,0,1,0,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N221plans <;> decide +kernel
def R015N222plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 3),(2, 8),(2, 9),(4, 6),(5, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 3),(2, 8),(2, 9),(4, 6),(5, 6)]⟩]
theorem R015N222 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false]] 10 [31,20,18,16,10,9,9,0,0,0] [0,1,1,2,0,0,0,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N222plans <;> decide +kernel
def R015N223plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 3),(2, 6),(2, 8),(4, 9),(5, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 3),(2, 6),(2, 8),(4, 9),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 3),(2, 6),(2, 8),(4, 6),(5, 9)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 3),(2, 6),(2, 8),(4, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 3),(1, 5),(1, 7),(2, 3),(2, 6),(2, 8),(4, 5),(6, 9)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 2),(0, 4),(1, 5),(2, 3),(2, 6),(2, 8),(4, 5),(6, 9)]⟩]
theorem R015N223 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false]] 10 [31,20,18,17,10,9,8,0,0,0] [0,1,1,1,0,0,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N223plans <;> decide +kernel
end EFLQuadHallTree
