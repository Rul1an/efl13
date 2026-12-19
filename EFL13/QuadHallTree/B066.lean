module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B064
public import EFL13.QuadHallTree.B065
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R010N014 : EFLQuadHall.Node [[false,false,true,true,true,false,false,true,false,false,false,false]] 12 [8,6,5,5,5,4,4,3,2,2,0,0] [4,3,1,1,1,2,2,0,1,1,0,0] [4,3,2,2,2,2,2,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,true,true,false,true,true,false,false],[false,true,false,false,true,false,false,true,true,false,false],[false,true,false,false,true,true,false,true,false,false,false],[false,true,true,false,false,false,false,true,true,false,false],[false,true,true,false,true,false,false,true,false,false,false],[false,true,true,false,true,true,false,false,false,false,false],[false,true,true,true,false,false,false,true,false,false,false],[false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,true,true,false,false],[true,false,false,false,true,true,false,true,false,false,false],[true,true,false,false,false,false,false,true,true,false,false],[true,true,false,false,true,false,false,true,false,false,false],[true,true,false,false,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,true,false,false,false],[true,true,true,false,true,false,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R010N015,R010N016,R010N017,R010N018,R010N019,R010N020,R010N021,R010N022,R010N023,R010N024,R010N025,R010N026,R010N027,R010N028,R010N029,R010N030,True.intro⟩
def R010N032plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(1, 8),(1, 9),(1, 10),(2, 3),(2, 4),(2, 7),(5, 6)],[],[(1, 8),(1, 7),(1, 9),(1, 10),(2, 3),(0, 3),(0, 4),(0, 5),(0, 6),(2, 4),(2, 7),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(1, 8),(1, 9),(1, 10),(2, 3),(2, 4),(2, 5),(6, 7)],[],[(1, 8),(1, 7),(1, 9),(1, 10),(2, 3),(0, 3),(0, 4),(0, 5),(0, 6),(2, 4),(2, 5),(6, 7)]⟩]
theorem R010N032 : EFLQuadHall.Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,true,false,false]] 11 [12,10,10,10,10,9,5,5,5,0,0] [3,1,1,1,1,1,0,0,0,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N032plans <;> decide +kernel
def R010N033plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(1, 8),(1, 9),(1, 10),(2, 4),(2, 5),(2, 7),(6, 7)],[],[(1, 8),(1, 3),(0, 3),(0, 4),(0, 5),(0, 6),(1, 9),(1, 10),(2, 4),(2, 5),(2, 7),(6, 7)]⟩]
theorem R010N033 : EFLQuadHall.Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,false,true,true,true,false,false]] 11 [12,11,10,10,10,8,5,5,5,0,0] [3,0,1,1,1,2,0,0,0,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N033plans <;> decide +kernel
def R010N034plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(1, 7),(1, 8),(1, 9),(2, 4),(2, 5),(2, 7),(6, 10)],[],[(1, 8),(1, 3),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(1, 9),(2, 4),(2, 5),(2, 7),(6, 10)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(1, 7),(1, 8),(1, 9),(2, 4),(2, 5),(2, 6),(7, 10)],[],[(1, 8),(1, 3),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(1, 9),(2, 4),(2, 5),(2, 6),(7, 10)]⟩]
theorem R010N034 : EFLQuadHall.Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,true,false,false,false]] 11 [12,11,10,10,10,9,5,5,4,0,0] [3,0,1,1,1,1,0,0,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N034plans <;> decide +kernel
def R010N035plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(1, 4),(1, 8),(1, 9),(2, 5),(2, 6),(2, 7),(7, 10)],[],[(1, 8),(1, 3),(0, 3),(0, 4),(0, 5),(0, 6),(1, 4),(1, 9),(2, 5),(2, 6),(2, 7),(7, 10)]⟩]
theorem R010N035 : EFLQuadHall.Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,true,false,false,false,true,true,false,false,false]] 11 [12,11,11,10,10,8,5,5,4,0,0] [3,0,0,1,1,2,0,0,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N035plans <;> decide +kernel
def R010N036plans : List Cert := [
]
theorem R010N036 : EFLQuadHall.Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,true,false,false,false,false]] 11 [12,11,11,10,10,9,5,4,4,0,0] [3,0,0,1,1,1,0,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N036plans <;> decide +kernel
def R010N037plans : List Cert := [
]
theorem R010N037 : EFLQuadHall.Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,true,true,false,false,true,false,false,false,false]] 11 [12,11,11,11,10,8,5,4,4,0,0] [3,0,0,0,1,2,0,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N037plans <;> decide +kernel
def R010N038plans : List Cert := [
]
theorem R010N038 : EFLQuadHall.Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,true,true,false,true,false,false,false,false,false]] 11 [12,11,11,11,10,9,4,4,4,0,0] [3,0,0,0,1,1,1,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N038plans <;> decide +kernel
end EFLQuadHallTree
