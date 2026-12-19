module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B190
public import EFL13.QuadHallTree.B191
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R020N020plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 4),(1, 7),(2, 3),(2, 5),(3, 4),(3, 5),(3, 8)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 4),(1, 7),(2, 3),(2, 5),(3, 4),(3, 5),(3, 8)]⟩]
theorem R020N020 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false]] 11 [19,16,15,8,6,5,4,0,0,0,0] [2,4,1,2,0,0,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N020plans <;> decide +kernel
def R020N021plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 4),(1, 5),(2, 3),(2, 7),(3, 4),(3, 5),(3, 8)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 3),(2, 7),(3, 4),(3, 5),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 4),(1, 5),(2, 3),(2, 5),(3, 4),(3, 7),(3, 8)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 3),(2, 5),(3, 4),(3, 7),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 4),(1, 5),(2, 3),(2, 4),(3, 5),(3, 7),(3, 8)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 4),(1, 5),(2, 3),(2, 4),(3, 5),(3, 7),(3, 8)]⟩]
theorem R020N021 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [19,16,15,9,6,4,4,0,0,0,0] [2,4,1,1,0,1,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N021plans <;> decide +kernel
def R020N022plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 7),(2, 4),(2, 5),(3, 4),(3, 5),(3, 8)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 7),(2, 4),(2, 5),(3, 4),(3, 5),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 7),(2, 3),(2, 8),(3, 4),(3, 5),(4, 5)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 7),(2, 3),(2, 8),(3, 4),(3, 5),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 7),(2, 3),(2, 5),(3, 4),(3, 8),(4, 5)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 7),(2, 3),(2, 5),(3, 4),(3, 8),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 7),(2, 3),(2, 4),(3, 5),(3, 8),(4, 5)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 7),(2, 3),(2, 4),(3, 5),(3, 8),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 7),(2, 3),(2, 4),(3, 4),(3, 5),(5, 8)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 7),(2, 3),(2, 4),(3, 4),(3, 5),(5, 8)]⟩]
theorem R020N022 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false]] 11 [19,17,14,8,6,5,4,0,0,0,0] [2,3,2,2,0,0,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N022plans <;> decide +kernel
def R020N023plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 5),(2, 4),(2, 7),(3, 4),(3, 5),(3, 8)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 4),(2, 7),(3, 4),(3, 5),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 5),(2, 4),(2, 5),(3, 4),(3, 7),(3, 8)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 4),(2, 5),(3, 4),(3, 7),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 5),(2, 3),(2, 7),(3, 4),(3, 8),(4, 5)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 7),(3, 4),(3, 8),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(3, 7),(3, 8),(4, 5)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(3, 7),(3, 8),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(3, 4),(3, 7),(5, 8)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(3, 4),(3, 7),(5, 8)]⟩]
theorem R020N023 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [19,17,14,9,6,4,4,0,0,0,0] [2,3,2,1,0,1,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N023plans <;> decide +kernel
def R020N024plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 4),(2, 5),(2, 7),(3, 4),(3, 5),(3, 8)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 5),(2, 7),(3, 4),(3, 5),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 4),(2, 4),(2, 5),(3, 5),(3, 7),(3, 8)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 4),(2, 5),(3, 5),(3, 7),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 4),(2, 3),(2, 7),(3, 5),(3, 8),(4, 5)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 7),(3, 5),(3, 8),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 4),(2, 3),(2, 7),(3, 4),(3, 5),(5, 8)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 7),(3, 4),(3, 5),(5, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 7),(3, 8),(4, 5)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 7),(3, 8),(4, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 4),(3, 7),(5, 8)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 4),(3, 7),(5, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 6),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(3, 5),(3, 7),(5, 8)],[],[(0, 6),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(3, 5),(3, 7),(5, 8)]⟩]
theorem R020N024 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,17,15,8,6,4,4,0,0,0,0] [2,3,1,2,0,1,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N024plans <;> decide +kernel
theorem R020N010 : EFLQuadHall.Node [[true,true,false,true,false,true,false,false,false,false,false,false]] 12 [9,9,8,7,4,3,2,2,0,0,0,0] [3,3,4,2,2,0,1,1,0,0,0,0] [4,4,4,3,2,1,1,1,0,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,false,true,true,false,false,false,false],[false,false,true,false,false,true,true,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R020N011,R020N012,R020N013,R020N014,R020N015,R020N016,R020N017,R020N018,R020N019,R020N020,R020N021,R020N022,R020N023,R020N024,True.intro⟩
def R020N026plans : List Cert := [
]
theorem R020N026 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false]] 11 [18,16,14,10,5,5,5,0,0,0,0] [3,4,2,1,0,0,0,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N026plans <;> decide +kernel
def R020N027plans : List Cert := [
]
theorem R020N027 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false]] 11 [18,16,14,11,5,5,4,0,0,0,0] [3,4,2,0,0,0,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N027plans <;> decide +kernel
end EFLQuadHallTree
