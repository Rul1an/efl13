module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B120
public import EFL13.QuadHallTree.B121
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R014N046 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false]] 12 [9,8,5,5,4,4,3,2,2,2,0,0] [3,4,1,1,2,2,0,1,1,1,0,0] [4,4,2,2,2,2,1,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,true,true,false,false],[false,false,false,true,false,false,true,true,false,false,false],[false,false,false,true,true,false,true,false,false,false,false],[false,true,false,false,false,false,true,true,false,false,false],[false,true,false,true,false,false,true,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false],[true,false,false,true,false,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R014N047,R014N048,R014N049,R014N050,R014N051,R014N052,R014N053,R014N054,R014N055,R014N056,R014N057,R014N058,R014N059,R014N060,True.intro⟩
def R014N062plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(1, 8),(1, 9),(2, 3),(2, 4),(2, 6),(2, 10),(5, 6)],[],[(1, 7),(1, 8),(0, 1),(0, 3),(0, 4),(0, 5),(1, 9),(2, 3),(2, 4),(2, 6),(2, 10),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(1, 8),(1, 9),(2, 3),(2, 4),(2, 5),(2, 6),(6, 10)],[],[(1, 7),(1, 8),(0, 1),(0, 3),(0, 4),(0, 5),(1, 9),(2, 3),(2, 4),(2, 5),(2, 6),(6, 10)]⟩]
theorem R014N062 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false]] 11 [16,10,10,10,8,5,5,5,4,0,0] [4,1,1,1,2,0,0,0,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N062plans <;> decide +kernel
def R014N063plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(1, 8),(2, 3),(2, 6),(2, 9),(2, 10),(4, 5)],[],[(1, 7),(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 8),(2, 3),(2, 6),(2, 9),(2, 10),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(1, 8),(2, 3),(2, 4),(2, 9),(2, 10),(5, 6)],[],[(1, 7),(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 8),(2, 3),(2, 4),(2, 9),(2, 10),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(1, 8),(2, 3),(2, 4),(2, 6),(2, 9),(5, 10)],[],[(1, 7),(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 8),(2, 3),(2, 4),(2, 6),(2, 9),(5, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(1, 8),(2, 3),(2, 4),(2, 5),(2, 9),(6, 10)],[],[(1, 7),(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 8),(2, 3),(2, 4),(2, 5),(2, 9),(6, 10)]⟩]
theorem R014N063 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false]] 11 [16,10,10,10,9,5,5,4,4,0,0] [4,1,1,1,1,0,0,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N063plans <;> decide +kernel
def R014N064plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 7),(1, 8),(2, 4),(2, 6),(2, 9),(2, 10),(5, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(1, 8),(2, 4),(2, 6),(2, 9),(2, 10),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 7),(1, 8),(2, 4),(2, 5),(2, 6),(2, 9),(6, 10)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(1, 8),(2, 4),(2, 5),(2, 6),(2, 9),(6, 10)]⟩]
theorem R014N064 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false]] 11 [16,11,10,10,8,5,5,4,4,0,0] [4,0,1,1,2,0,0,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N064plans <;> decide +kernel
def R014N065plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(1, 7),(2, 6),(2, 8),(2, 9),(2, 10),(4, 5)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(2, 6),(2, 8),(2, 9),(2, 10),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(1, 7),(2, 4),(2, 8),(2, 9),(2, 10),(5, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(2, 4),(2, 8),(2, 9),(2, 10),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(1, 7),(2, 4),(2, 6),(2, 8),(2, 9),(5, 10)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(2, 4),(2, 6),(2, 8),(2, 9),(5, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(1, 7),(2, 4),(2, 5),(2, 8),(2, 9),(6, 10)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(2, 4),(2, 5),(2, 8),(2, 9),(6, 10)]⟩]
theorem R014N065 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false]] 11 [16,11,10,10,9,5,4,4,4,0,0] [4,0,1,1,1,0,1,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N065plans <;> decide +kernel
def R014N066plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 7),(2, 6),(2, 8),(2, 9),(2, 10),(5, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(1, 4),(2, 8),(2, 6),(2, 9),(2, 10),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 7),(2, 5),(2, 6),(2, 8),(2, 9),(6, 10)],[],[(1, 7),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(1, 4),(2, 5),(2, 6),(2, 8),(2, 9),(6, 10)]⟩]
theorem R014N066 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false]] 11 [16,11,11,10,8,5,4,4,4,0,0] [4,0,0,1,2,0,1,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N066plans <;> decide +kernel
def R014N067plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 6),(2, 7),(2, 8),(2, 9),(2, 10),(5, 6)],[],[(2, 7),(2, 8),(2, 9),(2, 10),(5, 6),(0, 5),(0, 3),(0, 1),(0, 4),(1, 3),(1, 4),(1, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 6),(2, 6),(2, 7),(2, 8),(2, 9),(5, 10)],[],[(2, 7),(2, 6),(1, 6),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(1, 4),(2, 8),(2, 9),(5, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 6),(2, 5),(2, 7),(2, 8),(2, 9),(6, 10)],[],[(2, 7),(2, 5),(0, 5),(0, 3),(0, 1),(0, 4),(1, 3),(1, 4),(1, 6),(2, 8),(2, 9),(6, 10)]⟩]
theorem R014N067 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false]] 11 [16,11,11,10,9,4,4,4,4,0,0] [4,0,0,1,1,1,1,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N067plans <;> decide +kernel
def R014N068plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 3),(1, 4),(1, 5),(2, 6),(2, 7),(2, 8),(2, 9),(6, 10)],[(0, 5),(1, 4)],[(0, 4),(0, 1),(0, 3),(1, 3),(1, 5),(2, 7),(2, 6),(2, 8),(2, 9),(6, 10)]⟩]
theorem R014N068 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [16,11,11,11,8,4,4,4,4,0,0] [4,0,0,0,2,1,1,1,1,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N068plans <;> decide +kernel
end EFLQuadHallTree
