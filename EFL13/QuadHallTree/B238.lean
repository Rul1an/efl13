module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B237
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R062N016plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 9),(2, 6),(3, 6),(4, 5)],[],[(1, 9),(1, 2),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(2, 6),(3, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 9),(2, 6),(3, 5),(4, 6)],[],[(1, 9),(1, 2),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(2, 6),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 9),(2, 6),(3, 4),(5, 6)],[],[(1, 9),(1, 2),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(2, 6),(3, 4),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 9),(2, 5),(3, 6),(4, 6)],[],[(1, 9),(1, 2),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(2, 5),(3, 6),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 9),(2, 3),(4, 6),(5, 6)],[],[(1, 9),(1, 2),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(2, 3),(4, 6),(5, 6)]⟩]
theorem R062N016 : EFLQuadHall.Node [[true,true,true,true,false,false,true,true,false,false,false,false],[true,false,false,true,false,false,false,true,false,false,false]] 11 [15,10,10,9,8,6,6,5,0,0,0] [1,1,1,1,2,0,0,0,0,0,0] [3,2,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R062N016plans <;> decide +kernel
def R062N017plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 6),(2, 5),(3, 9),(4, 6)],[],[(2, 5),(1, 2),(0, 2),(0, 7),(0, 1),(0, 3),(0, 4),(0, 8),(1, 5),(1, 6),(3, 9),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 6),(2, 5),(3, 6),(4, 9)],[],[(2, 5),(1, 2),(0, 2),(0, 7),(0, 1),(0, 3),(0, 4),(0, 8),(1, 5),(1, 6),(3, 6),(4, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 6),(2, 5),(3, 4),(6, 9)],[],[(2, 5),(1, 2),(0, 2),(0, 7),(0, 1),(0, 3),(0, 4),(0, 8),(1, 5),(1, 6),(3, 4),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 6),(2, 3),(4, 9),(5, 6)],[],[(2, 3),(1, 2),(0, 2),(0, 3),(0, 1),(0, 4),(0, 7),(0, 8),(1, 5),(1, 6),(4, 9),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 6),(2, 3),(4, 5),(6, 9)],[],[(2, 3),(1, 2),(0, 2),(0, 3),(0, 1),(0, 4),(0, 7),(0, 8),(1, 5),(1, 6),(4, 5),(6, 9)]⟩]
theorem R062N017 : EFLQuadHall.Node [[true,true,true,true,false,false,true,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [15,10,10,9,9,6,6,4,0,0,0] [1,1,1,1,1,0,0,1,0,0,0] [3,2,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R062N017plans <;> decide +kernel
def R062N018plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 9),(2, 5),(4, 6),(5, 6)],[],[(1, 9),(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(2, 5),(4, 6),(5, 6)]⟩]
theorem R062N018 : EFLQuadHall.Node [[true,true,true,true,false,false,true,true,false,false,false,false],[true,true,false,false,false,false,false,true,false,false,false]] 11 [15,11,10,8,8,6,6,5,0,0,0] [1,0,1,2,2,0,0,0,0,0,0] [3,2,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R062N018plans <;> decide +kernel
def R062N019plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(2, 6),(4, 9),(5, 6)],[],[(2, 6),(1, 2),(0, 2),(0, 7),(0, 1),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(4, 9),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(2, 6),(4, 6),(5, 9)],[],[(2, 6),(1, 2),(0, 2),(0, 7),(0, 1),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(4, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(2, 6),(4, 5),(6, 9)],[],[(2, 6),(1, 2),(0, 2),(0, 7),(0, 1),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(4, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(2, 5),(4, 6),(6, 9)],[],[(2, 5),(1, 2),(0, 2),(0, 7),(0, 1),(0, 3),(0, 4),(0, 8),(1, 3),(1, 5),(4, 6),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(2, 4),(5, 6),(6, 9)],[],[(2, 4),(1, 2),(0, 2),(0, 4),(0, 1),(0, 3),(0, 7),(0, 8),(1, 3),(1, 5),(5, 6),(6, 9)]⟩]
theorem R062N019 : EFLQuadHall.Node [[true,true,true,true,false,false,true,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [15,11,10,9,8,6,6,4,0,0,0] [1,0,1,1,2,0,0,1,0,0,0] [3,2,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R062N019plans <;> decide +kernel
def R062N020plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(2, 5),(5, 6),(6, 9)],[],[(2, 5),(1, 2),(0, 2),(0, 7),(0, 1),(0, 3),(0, 4),(0, 8),(1, 3),(1, 4),(5, 6),(6, 9)]⟩]
theorem R062N020 : EFLQuadHall.Node [[true,true,true,true,false,false,true,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [15,11,11,8,8,6,6,4,0,0,0] [1,0,0,2,2,0,0,1,0,0,0] [3,2,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R062N020plans <;> decide +kernel
theorem R062N010 : EFLQuadHall.Node [[true,true,true,true,false,false,true,true,false,false,false,false]] 12 [9,7,5,5,4,4,3,3,2,0,0,0] [3,2,1,1,2,2,0,0,1,0,0,0] [4,3,2,2,2,2,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,true,false,false,true,false,false,false],[false,true,false,true,false,false,false,true,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,true,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,true,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,true,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R062N011,R062N012,R062N013,R062N014,R062N015,R062N016,R062N017,R062N018,R062N019,R062N020,True.intro⟩
def R062N022plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 6),(1, 8),(1, 9),(2, 3),(2, 6),(4, 5)],[],[(1, 8),(1, 6),(1, 9),(0, 1),(0, 7),(0, 2),(0, 3),(0, 4),(0, 5),(2, 3),(2, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 6),(1, 8),(1, 9),(2, 3),(2, 4),(5, 6)],[],[(1, 8),(1, 6),(1, 9),(0, 1),(0, 7),(0, 2),(0, 3),(0, 4),(0, 5),(2, 3),(2, 4),(5, 6)]⟩]
theorem R062N022 : EFLQuadHall.Node [[true,true,true,true,true,false,true,false,false,false,false,false],[false,false,false,false,true,false,true,true,false,false,false]] 11 [14,10,10,10,9,6,5,5,0,0,0] [2,1,1,1,1,0,0,0,0,0,0] [3,2,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R062N022plans <;> decide +kernel
def R062N023plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 3),(1, 8),(1, 9),(2, 4),(2, 6),(5, 6)],[],[(1, 8),(1, 3),(1, 9),(0, 1),(0, 3),(0, 2),(0, 4),(0, 5),(0, 7),(2, 4),(2, 6),(5, 6)]⟩]
theorem R062N023 : EFLQuadHall.Node [[true,true,true,true,true,false,true,false,false,false,false,false],[false,true,false,false,false,false,true,true,false,false,false]] 11 [14,11,10,10,8,6,5,5,0,0,0] [2,0,1,1,2,0,0,0,0,0,0] [3,2,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R062N023plans <;> decide +kernel
end EFLQuadHallTree
