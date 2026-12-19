module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R014N021plans : List Cert := [
]
theorem R014N021 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[false,true,true,false,false,false,true,true,false,false,false]] 11 [16,11,11,10,8,6,5,5,4,0,0] [4,0,0,1,2,0,0,0,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N021plans <;> decide +kernel
def R014N022plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 3),(1, 4),(1, 6),(1, 8),(2, 5),(2, 6),(2, 9),(2, 10)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 6),(1, 8),(2, 5),(2, 6),(2, 9),(2, 10)]⟩]
theorem R014N022 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[false,true,true,false,true,false,true,false,false,false,false]] 11 [16,11,11,10,9,6,5,4,4,0,0] [4,0,0,1,1,0,0,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N022plans <;> decide +kernel
def R014N023plans : List Cert := [
]
theorem R014N023 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[false,true,true,true,false,false,true,false,false,false,false]] 11 [16,11,11,11,8,6,5,4,4,0,0] [4,0,0,0,2,0,0,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N023plans <;> decide +kernel
def R014N024plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 3),(1, 4),(1, 5),(1, 6),(2, 6),(2, 8),(2, 9),(2, 10)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 5),(1, 6),(2, 6),(2, 8),(2, 9),(2, 10)]⟩]
theorem R014N024 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[false,true,true,true,true,false,false,false,false,false,false]] 11 [16,11,11,11,9,6,4,4,4,0,0] [4,0,0,0,1,0,1,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N024plans <;> decide +kernel
def R014N025plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 8),(1, 9),(1, 10),(2, 3),(2, 4),(2, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 8),(1, 9),(1, 2),(1, 10),(2, 3),(2, 4),(2, 6),(5, 6)]⟩]
theorem R014N025 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[true,false,false,false,false,false,true,true,true,false,false]] 11 [17,10,10,10,8,6,5,5,5,0,0] [3,1,1,1,2,0,0,0,0,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N025plans <;> decide +kernel
def R014N026plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 6),(1, 8),(1, 9),(2, 3),(2, 6),(2, 10),(4, 5)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 8),(1, 6),(1, 2),(1, 9),(2, 3),(2, 6),(2, 10),(4, 5)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 6),(1, 8),(1, 9),(2, 3),(2, 4),(2, 10),(5, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 8),(1, 6),(1, 2),(1, 9),(2, 3),(2, 4),(2, 10),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 6),(1, 8),(1, 9),(2, 3),(2, 4),(2, 6),(5, 10)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 8),(1, 6),(1, 2),(1, 9),(2, 3),(2, 4),(2, 6),(5, 10)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 6),(1, 8),(1, 9),(2, 3),(2, 4),(2, 5),(6, 10)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 8),(1, 6),(1, 2),(1, 9),(2, 3),(2, 4),(2, 5),(6, 10)]⟩]
theorem R014N026 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[true,false,false,false,true,false,true,true,false,false,false]] 11 [17,10,10,10,9,6,5,5,4,0,0] [3,1,1,1,1,0,0,0,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N026plans <;> decide +kernel
def R014N027plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 8),(1, 9),(2, 4),(2, 6),(2, 10),(5, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 3),(1, 8),(1, 2),(1, 9),(2, 4),(2, 6),(2, 10),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 8),(1, 9),(2, 4),(2, 5),(2, 6),(6, 10)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 3),(1, 8),(1, 2),(1, 9),(2, 4),(2, 5),(2, 6),(6, 10)]⟩]
theorem R014N027 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false]] 11 [17,11,10,10,8,6,5,5,4,0,0] [3,0,1,1,2,0,0,0,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N027plans <;> decide +kernel
def R014N028plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 6),(1, 8),(2, 6),(2, 9),(2, 10),(4, 5)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(1, 2),(1, 8),(2, 6),(2, 9),(2, 10),(4, 5)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 6),(1, 8),(2, 4),(2, 9),(2, 10),(5, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(1, 2),(1, 8),(2, 4),(2, 9),(2, 10),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 6),(1, 8),(2, 4),(2, 6),(2, 9),(5, 10)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(1, 2),(1, 8),(2, 4),(2, 6),(2, 9),(5, 10)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 6),(1, 8),(2, 4),(2, 5),(2, 9),(6, 10)],[],[(0, 7),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(1, 2),(1, 8),(2, 4),(2, 5),(2, 9),(6, 10)]⟩]
theorem R014N028 : EFLQuadHall.Node [[false,false,true,true,true,false,true,false,false,false,false,false],[true,true,false,false,true,false,true,false,false,false,false]] 11 [17,11,10,10,9,6,5,4,4,0,0] [3,0,1,1,1,0,0,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N028plans <;> decide +kernel
end EFLQuadHallTree
