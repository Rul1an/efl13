module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B165
public import EFL13.QuadHallTree.B166
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R016N024plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 7),(1, 2),(1, 4),(1, 8),(2, 3),(2, 4),(2, 6),(3, 6),(4, 5)],[],[(0, 7),(0, 3),(0, 1),(0, 5),(1, 4),(1, 2),(1, 8),(2, 3),(2, 4),(2, 6),(3, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 7),(1, 2),(1, 4),(1, 8),(2, 3),(2, 4),(2, 6),(3, 5),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 5),(1, 4),(1, 2),(1, 8),(2, 3),(2, 4),(2, 6),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 7),(1, 2),(1, 4),(1, 8),(2, 3),(2, 4),(2, 5),(3, 6),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 5),(1, 4),(1, 2),(1, 8),(2, 3),(2, 4),(2, 5),(3, 6),(4, 6)]⟩]
theorem R016N024 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false],[true,false,true,false,false,false,true,false,false,false,false]] 11 [17,14,13,10,8,6,5,0,0,0,0] [3,2,2,1,2,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N024plans <;> decide +kernel
def R016N025plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 7),(1, 2),(1, 4),(1, 6),(2, 3),(2, 4),(2, 8),(3, 6),(4, 5)],[],[(0, 7),(0, 3),(0, 1),(0, 5),(1, 4),(1, 2),(1, 6),(2, 3),(2, 4),(2, 8),(3, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 7),(1, 2),(1, 4),(1, 6),(2, 3),(2, 4),(2, 8),(3, 5),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 5),(1, 4),(1, 2),(1, 6),(2, 3),(2, 4),(2, 8),(3, 5),(4, 6)]⟩]
theorem R016N025 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false]] 11 [17,14,13,10,9,6,4,0,0,0,0] [3,2,2,1,1,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N025plans <;> decide +kernel
def R016N026plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 7),(1, 2),(1, 4),(1, 5),(2, 3),(2, 4),(2, 8),(3, 6),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 5),(1, 4),(1, 2),(1, 5),(2, 3),(2, 4),(2, 8),(3, 6),(4, 6)]⟩]
theorem R016N026 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [17,14,13,11,8,6,4,0,0,0,0] [3,2,2,0,2,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N026plans <;> decide +kernel
def R016N027plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 7),(1, 2),(1, 3),(1, 8),(2, 3),(2, 4),(2, 6),(4, 5),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 5),(1, 3),(1, 2),(1, 8),(2, 3),(2, 4),(2, 6),(4, 5),(4, 6)]⟩]
theorem R016N027 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false]] 11 [17,15,12,10,8,6,5,0,0,0,0] [3,1,3,1,2,0,0,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N027plans <;> decide +kernel
def R016N028plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 7),(1, 2),(1, 3),(1, 6),(2, 3),(2, 4),(2, 8),(4, 5),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 5),(1, 3),(1, 2),(1, 6),(2, 3),(2, 4),(2, 8),(4, 5),(4, 6)]⟩]
theorem R016N028 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false]] 11 [17,15,12,10,9,6,4,0,0,0,0] [3,1,3,1,1,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N028plans <;> decide +kernel
def R016N029plans : List Cert := [
]
theorem R016N029 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [17,15,12,11,8,6,4,0,0,0,0] [3,1,3,0,2,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N029plans <;> decide +kernel
def R016N030plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 7),(1, 2),(1, 3),(1, 4),(2, 4),(2, 6),(2, 8),(3, 6),(4, 5)],[],[(0, 7),(0, 3),(0, 1),(0, 5),(1, 3),(1, 2),(1, 4),(2, 4),(2, 6),(2, 8),(3, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 7),(1, 2),(1, 3),(1, 4),(2, 4),(2, 6),(2, 8),(3, 5),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 5),(1, 3),(1, 2),(1, 4),(2, 4),(2, 6),(2, 8),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 7),(1, 2),(1, 3),(1, 4),(2, 4),(2, 5),(2, 8),(3, 6),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 5),(1, 3),(1, 2),(1, 4),(2, 4),(2, 5),(2, 8),(3, 6),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 6),(2, 8),(4, 5),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 5),(1, 3),(1, 2),(1, 4),(2, 3),(2, 6),(2, 8),(4, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(2, 8),(4, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 5),(1, 3),(1, 2),(1, 4),(2, 3),(2, 4),(2, 8),(4, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(2, 6),(4, 6),(5, 8)],[],[(0, 7),(0, 3),(0, 1),(0, 5),(1, 3),(1, 2),(1, 4),(2, 3),(2, 4),(2, 6),(4, 6),(5, 8)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(2, 6),(4, 5),(6, 8)],[],[(0, 7),(0, 3),(0, 1),(0, 5),(1, 3),(1, 2),(1, 4),(2, 3),(2, 4),(2, 6),(4, 5),(6, 8)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 5),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(2, 5),(4, 6),(6, 8)],[],[(0, 7),(0, 3),(0, 1),(0, 5),(1, 3),(1, 2),(1, 4),(2, 3),(2, 4),(2, 5),(4, 6),(6, 8)]⟩]
theorem R016N030 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [17,15,13,10,8,6,4,0,0,0,0] [3,1,2,1,2,0,1,0,0,0,0] [4,3,3,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R016N030plans <;> decide +kernel
theorem R016N010 : EFLQuadHall.Node [[true,false,true,false,true,false,true,false,false,false,false,false]] 12 [9,8,7,6,5,4,3,2,0,0,0,0] [3,4,2,3,1,2,0,1,0,0,0,0] [4,4,3,3,2,2,1,1,0,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,true,false,true,false,false,false,false],[false,false,true,false,true,false,true,false,false,false,false],[false,false,true,true,false,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,true,false,false,true,false,true,false,false,false,false],[false,true,false,true,false,false,true,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,false,true,false,false,false,false],[true,false,false,true,false,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,true,false,false,false,true,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R016N011,R016N012,R016N013,R016N014,R016N015,R016N016,R016N017,R016N018,R016N019,R016N020,R016N021,R016N022,R016N023,R016N024,R016N025,R016N026,R016N027,R016N028,R016N029,R016N030,True.intro⟩
end EFLQuadHallTree
