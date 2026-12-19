module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B233
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R061N016plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 9),(1, 10),(3, 5),(4, 6),(5, 6)],[],[(1, 9),(1, 2),(1, 10),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(3, 5),(4, 6),(5, 6)]⟩]
theorem R061N016 : EFLQuadHall.Node [[true,true,true,true,false,false,true,true,false,false,false,false],[true,false,false,false,false,false,false,true,true,false,false]] 11 [11,10,10,8,8,6,6,5,5,0,0] [0,1,1,2,2,0,0,0,0,0,0] [2,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R061N016plans <;> decide +kernel
def R061N017plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 9),(3, 10),(4, 6),(5, 6)],[],[(1, 9),(1, 2),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(3, 10),(4, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 9),(3, 6),(4, 10),(5, 6)],[],[(1, 9),(1, 2),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(3, 6),(4, 10),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 9),(3, 6),(4, 6),(5, 10)],[],[(1, 9),(1, 2),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(3, 6),(4, 6),(5, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 9),(3, 6),(4, 5),(6, 10)],[],[(1, 9),(1, 2),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(3, 6),(4, 5),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 9),(3, 5),(4, 6),(6, 10)],[],[(1, 9),(1, 2),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(3, 5),(4, 6),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 9),(3, 4),(5, 6),(6, 10)],[],[(1, 9),(1, 2),(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(3, 4),(5, 6),(6, 10)]⟩]
theorem R061N017 : EFLQuadHall.Node [[true,true,true,true,false,false,true,true,false,false,false,false],[true,false,false,true,false,false,false,true,false,false,false]] 11 [11,10,10,9,8,6,6,5,4,0,0] [0,1,1,1,2,0,0,0,1,0,0] [2,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R061N017plans <;> decide +kernel
def R061N018plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 6),(3, 9),(4, 10),(5, 6)],[],[(3, 9),(4, 10),(5, 6),(1, 5),(1, 2),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 6),(3, 9),(4, 5),(6, 10)],[],[(3, 9),(4, 5),(1, 5),(1, 2),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 6),(3, 5),(4, 9),(6, 10)],[],[(3, 5),(1, 5),(1, 2),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(4, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 5),(1, 6),(3, 4),(5, 9),(6, 10)],[],[(3, 4),(5, 9),(1, 5),(1, 2),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(6, 10)]⟩]
theorem R061N018 : EFLQuadHall.Node [[true,true,true,true,false,false,true,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [11,10,10,9,9,6,6,4,4,0,0] [0,1,1,1,1,0,0,1,1,0,0] [2,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R061N018plans <;> decide +kernel
def R061N019plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 9),(4, 5),(5, 6),(6, 10)],[],[(1, 9),(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(4, 5),(5, 6),(6, 10)]⟩]
theorem R061N019 : EFLQuadHall.Node [[true,true,true,true,false,false,true,true,false,false,false,false],[true,true,false,false,false,false,false,true,false,false,false]] 11 [11,11,10,8,8,6,6,5,4,0,0] [0,0,1,2,2,0,0,0,1,0,0] [2,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R061N019plans <;> decide +kernel
def R061N020plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(4, 9),(5, 6),(6, 10)],[],[(4, 9),(5, 6),(1, 5),(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(4, 6),(5, 9),(6, 10)],[],[(4, 6),(5, 9),(1, 5),(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 5),(4, 5),(6, 9),(6, 10)],[],[(4, 5),(1, 5),(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(6, 9),(6, 10)]⟩]
theorem R061N020 : EFLQuadHall.Node [[true,true,true,true,false,false,true,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [11,11,10,9,8,6,6,4,4,0,0] [0,0,1,1,2,0,0,1,1,0,0] [2,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R061N020plans <;> decide +kernel
def R061N021plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 7),(0, 8),(1, 2),(1, 3),(1, 4),(5, 6),(5, 9),(6, 10)],[(0, 4)],[(0, 7),(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 3),(1, 4),(5, 6),(5, 9),(6, 10)]⟩]
theorem R061N021 : EFLQuadHall.Node [[true,true,true,true,false,false,true,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [11,11,11,8,8,6,6,4,4,0,0] [0,0,0,2,2,0,0,1,1,0,0] [2,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R061N021plans <;> decide +kernel
theorem R061N013 : EFLQuadHall.Node [[true,true,true,true,false,false,true,true,false,false,false,false]] 12 [9,5,5,5,4,4,3,3,2,2,0,0] [3,1,1,1,2,2,0,0,1,1,0,0] [4,2,2,2,2,2,1,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,false,false,false,true,true,false,false],[false,false,false,true,true,false,false,true,false,false,false],[true,false,false,false,false,false,false,true,true,false,false],[true,false,false,true,false,false,false,true,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,true,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R061N014,R061N015,R061N016,R061N017,R061N018,R061N019,R061N020,R061N021,True.intro⟩
def R061N023plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 8),(1, 9),(1, 10),(2, 6),(3, 6),(4, 5)],[],[(1, 8),(1, 9),(1, 10),(0, 1),(0, 7),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 6),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 8),(1, 9),(1, 10),(2, 6),(3, 4),(5, 6)],[],[(1, 8),(1, 9),(1, 10),(0, 1),(0, 7),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 4),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 7),(1, 8),(1, 9),(1, 10),(2, 3),(4, 6),(5, 6)],[],[(1, 8),(1, 9),(1, 10),(0, 1),(0, 7),(0, 2),(0, 3),(0, 4),(0, 5),(2, 3),(4, 6),(5, 6)]⟩]
theorem R061N023 : EFLQuadHall.Node [[true,true,true,true,true,false,true,false,false,false,false,false],[false,false,false,false,false,false,true,true,true,false,false]] 11 [10,10,10,10,8,6,5,5,5,0,0] [1,1,1,1,2,0,0,0,0,0,0] [2,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R061N023plans <;> decide +kernel
end EFLQuadHallTree
