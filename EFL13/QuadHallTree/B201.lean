module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B200
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R023N002 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false]] 11 [10,10,10,10,8,8,8,5,4,4,0] [1,1,1,1,2,2,2,0,1,1,0] [2,2,2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R023N003,R023N004,R023N014,True.intro⟩
def R023N017plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 10),(4, 11),(5, 7),(6, 8),(7, 8)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 10),(4, 11),(5, 7),(6, 8),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 10),(4, 7),(5, 11),(6, 8),(7, 8)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 10),(4, 7),(5, 11),(6, 8),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 10),(4, 7),(5, 8),(6, 11),(7, 8)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 10),(4, 7),(5, 8),(6, 11),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 10),(4, 7),(5, 8),(6, 8),(7, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 10),(4, 7),(5, 8),(6, 8),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 10),(4, 7),(5, 8),(6, 7),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 10),(4, 7),(5, 8),(6, 7),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 10),(4, 7),(5, 7),(6, 8),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 10),(4, 7),(5, 7),(6, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 10),(4, 7),(5, 6),(7, 8),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 10),(4, 7),(5, 6),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 10),(4, 6),(5, 7),(7, 8),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 10),(4, 6),(5, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 10),(4, 5),(6, 7),(7, 8),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 10),(4, 5),(6, 7),(7, 8),(8, 11)]⟩]
theorem R023N017 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,true,false,false]] 9 [40,40,36,32,32,18,17,16,0] [1,1,1,2,2,0,0,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N017plans <;> decide +kernel
def R023N019plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 10),(5, 11),(6, 8),(7, 8)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 10),(5, 11),(6, 8),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 10),(5, 8),(6, 11),(7, 8)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 10),(5, 8),(6, 11),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 10),(5, 8),(6, 8),(7, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 10),(5, 8),(6, 8),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 10),(5, 8),(6, 7),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 10),(5, 8),(6, 7),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 10),(5, 7),(6, 8),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 10),(5, 7),(6, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 10),(5, 6),(7, 8),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 10),(5, 6),(7, 8),(8, 11)]⟩]
theorem R023N019 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false]] 8 [80,72,66,64,36,33,32,0] [1,1,1,2,0,0,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N019plans <;> decide +kernel
def R023N020plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 8),(5, 10),(6, 11),(7, 8)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 8),(5, 10),(6, 11),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 8),(5, 10),(6, 8),(7, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 8),(5, 10),(6, 8),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 8),(5, 10),(6, 7),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 8),(5, 10),(6, 7),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 8),(5, 8),(6, 10),(7, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 8),(5, 8),(6, 10),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 8),(5, 7),(6, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 8),(5, 7),(6, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 8),(5, 6),(7, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 8),(5, 6),(7, 10),(8, 11)]⟩]
theorem R023N020 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,false,true,false,false,false,false]] 8 [80,72,66,65,36,32,32,0] [1,1,1,1,0,1,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N020plans <;> decide +kernel
def R023N021plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 7),(5, 10),(6, 8),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 7),(5, 10),(6, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 7),(5, 8),(6, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 7),(5, 8),(6, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 7),(5, 6),(8, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 7),(5, 6),(8, 10),(8, 11)]⟩]
theorem R023N021 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,true,false,false,false,false,false]] 8 [80,72,67,64,36,32,32,0] [1,1,0,2,0,1,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N021plans <;> decide +kernel
def R023N022plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 6),(5, 10),(7, 8),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 6),(5, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 6),(5, 8),(7, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 6),(5, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 6),(5, 7),(8, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 6),(5, 7),(8, 10),(8, 11)]⟩]
theorem R023N022 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false],[false,true,false,false,false,false,false,false]] 8 [80,73,66,64,36,32,32,0] [1,0,1,2,0,1,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N022plans <;> decide +kernel
def R023N023plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 5),(6, 10),(7, 8),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 5),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 5),(6, 8),(7, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 5),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 7),(4, 5),(6, 7),(8, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 7),(4, 5),(6, 7),(8, 10),(8, 11)]⟩]
theorem R023N023 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,72,66,64,36,32,32,0] [0,1,1,2,0,1,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N023plans <;> decide +kernel
theorem R023N018 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false]] 9 [40,40,36,33,32,18,16,16,0] [1,1,1,1,2,0,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false],[false,false,true,false,false,false,false,false],[false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R023N019,R023N020,R023N021,R023N022,R023N023,True.intro⟩
end EFLQuadHallTree
