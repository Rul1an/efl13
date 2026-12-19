module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R015N023plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 3),(1, 4),(1, 6),(1, 8),(2, 3),(2, 5),(2, 6),(2, 9)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 6),(1, 8),(2, 3),(2, 5),(2, 6),(2, 9)]⟩]
theorem R015N023 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[false,true,true,false,true,false,true,false,false,false,false]] 11 [16,15,11,10,9,6,5,4,0,0,0] [4,1,0,1,1,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N023plans <;> decide +kernel
def R015N024plans : List Cert := [
]
theorem R015N024 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[false,true,true,true,false,false,true,false,false,false,false]] 11 [16,15,11,11,8,6,5,4,0,0,0] [4,1,0,0,2,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N024plans <;> decide +kernel
def R015N025plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 3),(1, 4),(1, 5),(1, 6),(2, 3),(2, 6),(2, 8),(2, 9)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 5),(1, 6),(2, 3),(2, 6),(2, 8),(2, 9)]⟩]
theorem R015N025 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[false,true,true,true,true,false,false,false,false,false,false]] 11 [16,15,11,11,9,6,4,4,0,0,0] [4,1,0,0,1,0,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N025plans <;> decide +kernel
def R015N026plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 6),(1, 8),(1, 9),(2, 3),(2, 4),(2, 6),(3, 5)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 8),(1, 6),(1, 2),(1, 9),(2, 3),(2, 4),(2, 6),(3, 5)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 6),(1, 8),(1, 9),(2, 3),(2, 4),(2, 5),(3, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 8),(1, 6),(1, 2),(1, 9),(2, 3),(2, 4),(2, 5),(3, 6)]⟩]
theorem R015N026 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[true,false,false,false,true,false,true,true,false,false,false]] 11 [17,14,10,10,9,6,5,5,0,0,0] [3,2,1,1,1,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N026plans <;> decide +kernel
def R015N027plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 4),(1, 8),(1, 9),(2, 3),(2, 5),(2, 6),(3, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 4),(1, 8),(1, 2),(1, 9),(2, 3),(2, 5),(2, 6),(3, 6)]⟩]
theorem R015N027 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[true,false,true,false,false,false,true,true,false,false,false]] 11 [17,14,11,10,8,6,5,5,0,0,0] [3,2,0,1,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N027plans <;> decide +kernel
def R015N028plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 4),(1, 6),(1, 8),(2, 3),(2, 6),(2, 9),(3, 5)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 4),(1, 6),(1, 2),(1, 8),(2, 3),(2, 6),(2, 9),(3, 5)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 4),(1, 6),(1, 8),(2, 3),(2, 5),(2, 9),(3, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 4),(1, 6),(1, 2),(1, 8),(2, 3),(2, 5),(2, 9),(3, 6)]⟩]
theorem R015N028 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[true,false,true,false,true,false,true,false,false,false,false]] 11 [17,14,11,10,9,6,5,4,0,0,0] [3,2,0,1,1,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N028plans <;> decide +kernel
def R015N029plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 4),(1, 5),(1, 8),(2, 3),(2, 6),(2, 9),(3, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 4),(1, 5),(1, 2),(1, 8),(2, 3),(2, 6),(2, 9),(3, 6)]⟩]
theorem R015N029 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[true,false,true,true,false,false,true,false,false,false,false]] 11 [17,14,11,11,8,6,5,4,0,0,0] [3,2,0,0,2,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N029plans <;> decide +kernel
def R015N030plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 4),(1, 5),(1, 6),(2, 3),(2, 8),(2, 9),(3, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 4),(1, 5),(1, 2),(1, 6),(2, 3),(2, 8),(2, 9),(3, 6)]⟩]
theorem R015N030 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[true,false,true,true,true,false,false,false,false,false,false]] 11 [17,14,11,11,9,6,4,4,0,0,0] [3,2,0,0,1,0,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N030plans <;> decide +kernel
end EFLQuadHallTree
