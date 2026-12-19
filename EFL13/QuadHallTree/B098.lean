module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B096
public import EFL13.QuadHallTree.B097
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R011N058plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 8),(2, 6),(3, 7),(4, 9),(5, 7)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(2, 6),(3, 7),(4, 9),(5, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 8),(2, 6),(3, 7),(4, 7),(5, 9)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(2, 6),(3, 7),(4, 7),(5, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 8),(2, 6),(3, 7),(4, 5),(7, 9)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(2, 6),(3, 7),(4, 5),(7, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 8),(2, 6),(3, 4),(5, 7),(7, 9)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(2, 6),(3, 4),(5, 7),(7, 9)]⟩]
theorem R011N058 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,true,false,false,false,false],[false,false,false,true,false,false,false,false,false,false]] 10 [30,20,20,19,16,10,8,0,0,0] [1,1,1,0,2,0,1,0,0,0] [3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N058plans <;> decide +kernel
def R011N059plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 8),(2, 4),(3, 7),(5, 9),(6, 7)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(2, 4),(3, 7),(5, 9),(6, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 8),(2, 4),(3, 7),(5, 7),(6, 9)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(2, 4),(3, 7),(5, 7),(6, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 8),(2, 4),(3, 7),(5, 6),(7, 9)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(2, 4),(3, 7),(5, 6),(7, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 8),(2, 4),(3, 6),(5, 7),(7, 9)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(2, 4),(3, 6),(5, 7),(7, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 8),(2, 4),(3, 5),(6, 7),(7, 9)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(2, 4),(3, 5),(6, 7),(7, 9)]⟩]
theorem R011N059 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,true,false,false,false,false],[false,true,false,false,false,false,false,false,false,false]] 10 [30,21,20,18,16,10,8,0,0,0] [1,0,1,1,2,0,1,0,0,0] [3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N059plans <;> decide +kernel
theorem R011N056 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,true,false,false,false,false]] 11 [15,15,10,10,9,8,5,4,0,0,0] [1,1,1,1,1,2,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,true,false,false,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R011N057,R011N058,R011N059,True.intro⟩
def R011N060plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 7),(2, 6),(3, 7),(4, 8),(5, 9)],[],[(2, 6),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 7),(3, 7),(4, 8),(5, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 7),(2, 6),(3, 4),(5, 8),(7, 9)],[],[(2, 6),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 7),(3, 4),(5, 8),(7, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 7),(2, 4),(3, 6),(5, 8),(7, 9)],[],[(2, 4),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 7),(3, 6),(5, 8),(7, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 7),(2, 4),(3, 5),(6, 8),(7, 9)],[],[(2, 4),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 7),(3, 5),(6, 8),(7, 9)]⟩]
theorem R011N060 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,true,false,false,false,false,false]] 11 [15,15,10,10,9,9,4,4,0,0,0] [1,1,1,1,1,1,1,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N060plans <;> decide +kernel
def R011N061plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 8),(2, 6),(3, 7),(5, 9),(6, 7)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(2, 6),(3, 7),(5, 9),(6, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 8),(2, 6),(3, 7),(5, 7),(6, 9)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(2, 6),(3, 7),(5, 7),(6, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 8),(2, 6),(3, 7),(5, 6),(7, 9)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(2, 6),(3, 7),(5, 6),(7, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 8),(2, 6),(3, 6),(5, 7),(7, 9)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(2, 6),(3, 6),(5, 7),(7, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 8),(2, 6),(3, 5),(6, 7),(7, 9)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(2, 6),(3, 5),(6, 7),(7, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 8),(2, 5),(3, 6),(6, 7),(7, 9)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(2, 5),(3, 6),(6, 7),(7, 9)]⟩]
theorem R011N061 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,true,false,false,false,false]] 11 [15,15,11,10,8,8,5,4,0,0,0] [1,1,0,1,2,2,0,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N061plans <;> decide +kernel
def R011N062plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 6),(2, 7),(3, 7),(5, 8),(6, 9)],[],[(2, 7),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 6),(3, 7),(5, 8),(6, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 6),(2, 7),(3, 6),(5, 8),(7, 9)],[],[(2, 7),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 6),(3, 6),(5, 8),(7, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 6),(2, 7),(3, 5),(6, 8),(7, 9)],[],[(2, 7),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 6),(3, 5),(6, 8),(7, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 6),(2, 6),(3, 7),(5, 8),(7, 9)],[],[(2, 6),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 6),(3, 7),(5, 8),(7, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 6),(2, 6),(3, 5),(7, 8),(7, 9)],[],[(2, 6),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 6),(3, 5),(7, 8),(7, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 6),(2, 5),(3, 7),(6, 8),(7, 9)],[],[(2, 5),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 6),(3, 7),(6, 8),(7, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 6),(2, 5),(3, 6),(7, 8),(7, 9)],[],[(2, 5),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 6),(3, 6),(7, 8),(7, 9)]⟩]
theorem R011N062 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,true,false,true,false,false,false,false,false,false]] 11 [15,15,11,10,9,8,4,4,0,0,0] [1,1,0,1,1,2,1,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N062plans <;> decide +kernel
def R011N063plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 5),(2, 6),(3, 7),(6, 8),(7, 9)],[],[(2, 6),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 5),(3, 7),(6, 8),(7, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 5),(2, 6),(3, 6),(7, 8),(7, 9)],[],[(2, 6),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 5),(3, 6),(7, 8),(7, 9)]⟩]
theorem R011N063 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] 11 [15,15,11,11,8,8,4,4,0,0,0] [1,1,0,0,2,2,1,1,0,0,0] [3,3,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R011N063plans <;> decide +kernel
theorem R011N041 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false]] 12 [8,7,7,5,5,4,4,2,2,0,0,0] [4,2,2,1,1,2,2,1,1,0,0,0] [4,3,3,2,2,2,2,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,true,true,true,true,false,false,false],[false,false,true,false,true,false,true,true,false,false,false],[false,false,true,false,true,true,true,false,false,false,false],[false,false,true,true,false,false,true,true,false,false,false],[false,false,true,true,true,false,true,false,false,false,false],[false,false,true,true,true,true,false,false,false,false,false],[true,false,false,false,true,false,true,true,false,false,false],[true,false,false,false,true,true,true,false,false,false,false],[true,false,true,false,false,false,true,true,false,false,false],[true,false,true,false,true,false,true,false,false,false,false],[true,false,true,false,true,true,false,false,false,false,false],[true,false,true,true,false,false,true,false,false,false,false],[true,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[true,true,false,false,true,false,true,false,false,false,false],[true,true,false,false,true,true,false,false,false,false,false],[true,true,true,false,false,false,true,false,false,false,false],[true,true,true,false,true,false,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R011N042,R011N043,R011N044,R011N045,R011N046,R011N047,R011N048,R011N049,R011N050,R011N051,R011N052,R011N053,R011N054,R011N055,R011N056,R011N060,R011N061,R011N062,R011N063,True.intro⟩
end EFLQuadHallTree
