module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B037
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R006N014 : EFLQuadHall.Node [[true,false,true,true,false,false,false,false,true,false,false,false]] 12 [7,6,5,5,4,4,4,4,3,2,0,0] [2,3,1,1,2,2,2,2,0,1,0,0] [3,3,2,2,2,2,2,2,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R006N015,R006N023,R006N024,True.intro⟩
def R006N027plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 6),(2, 7),(2, 8),(3, 9),(4, 10),(5, 8)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 6),(2, 7),(2, 8),(3, 9),(4, 10),(5, 8)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 6),(2, 7),(2, 8),(3, 9),(4, 8),(5, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 6),(2, 7),(2, 8),(3, 9),(4, 8),(5, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 6),(2, 7),(2, 8),(3, 9),(4, 5),(8, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 6),(2, 7),(2, 8),(3, 9),(4, 5),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 6),(2, 7),(2, 8),(3, 8),(4, 9),(5, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 6),(2, 7),(2, 8),(3, 8),(4, 9),(5, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 6),(2, 7),(2, 8),(3, 4),(5, 9),(8, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 6),(2, 7),(2, 8),(3, 4),(5, 9),(8, 10)]⟩]
theorem R006N027 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false]] 10 [20,20,20,19,19,17,8,8,0,0] [1,1,1,0,0,1,1,1,0,0] [2,2,2,2,2,2,1,1,0,0] := by
  apply leaf _ _ _ _ _ R006N027plans <;> decide +kernel
def R006N028plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 3),(2, 6),(2, 8),(4, 9),(5, 10),(7, 8)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 6),(2, 8),(4, 9),(5, 10),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 3),(2, 6),(2, 8),(4, 9),(5, 8),(7, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 6),(2, 8),(4, 9),(5, 8),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 3),(2, 6),(2, 8),(4, 9),(5, 7),(8, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 6),(2, 8),(4, 9),(5, 7),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 3),(2, 6),(2, 8),(4, 8),(5, 9),(7, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 6),(2, 8),(4, 8),(5, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 3),(2, 6),(2, 8),(4, 7),(5, 9),(8, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 6),(2, 8),(4, 7),(5, 9),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 3),(2, 6),(2, 8),(4, 5),(7, 9),(8, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 6),(2, 8),(4, 5),(7, 9),(8, 10)]⟩]
theorem R006N028 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false]] 10 [21,20,20,19,18,17,8,8,0,0] [0,1,1,0,1,1,1,1,0,0] [2,2,2,2,2,2,1,1,0,0] := by
  apply leaf _ _ _ _ _ R006N028plans <;> decide +kernel
def R006N029plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 3),(2, 6),(2, 7),(4, 9),(5, 8),(8, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 6),(2, 7),(4, 9),(5, 8),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 3),(2, 6),(2, 7),(4, 8),(5, 9),(8, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 6),(2, 7),(4, 8),(5, 9),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 3),(2, 6),(2, 7),(4, 5),(8, 9),(8, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 6),(2, 7),(4, 5),(8, 9),(8, 10)]⟩]
theorem R006N029 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false]] 10 [21,20,20,19,19,16,8,8,0,0] [0,1,1,0,0,2,1,1,0,0] [2,2,2,2,2,2,1,1,0,0] := by
  apply leaf _ _ _ _ _ R006N029plans <;> decide +kernel
def R006N030plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 3),(2, 4),(2, 8),(5, 9),(6, 10),(7, 8)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 4),(2, 8),(5, 9),(6, 10),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 3),(2, 4),(2, 8),(5, 9),(6, 8),(7, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 4),(2, 8),(5, 9),(6, 8),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 3),(2, 4),(2, 8),(5, 9),(6, 7),(8, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 4),(2, 8),(5, 9),(6, 7),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 3),(2, 4),(2, 8),(5, 8),(6, 9),(7, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 4),(2, 8),(5, 8),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 3),(2, 4),(2, 8),(5, 6),(7, 9),(8, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 4),(2, 8),(5, 6),(7, 9),(8, 10)]⟩]
theorem R006N030 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false]] 10 [21,21,20,18,18,17,8,8,0,0] [0,0,1,1,1,1,1,1,0,0] [2,2,2,2,2,2,1,1,0,0] := by
  apply leaf _ _ _ _ _ R006N030plans <;> decide +kernel
def R006N031plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 3),(2, 4),(2, 6),(5, 9),(7, 8),(8, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 4),(2, 6),(5, 9),(7, 8),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 3),(2, 4),(2, 6),(5, 8),(7, 9),(8, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 4),(2, 6),(5, 8),(7, 9),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 3),(2, 4),(2, 6),(5, 7),(8, 9),(8, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 4),(2, 6),(5, 7),(8, 9),(8, 10)]⟩]
theorem R006N031 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false]] 10 [21,21,20,19,18,16,8,8,0,0] [0,0,1,0,1,2,1,1,0,0] [2,2,2,2,2,2,1,1,0,0] := by
  apply leaf _ _ _ _ _ R006N031plans <;> decide +kernel
def R006N032plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 3),(2, 4),(2, 5),(6, 9),(7, 8),(8, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 4),(2, 5),(6, 9),(7, 8),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 3),(2, 4),(2, 5),(6, 8),(7, 9),(8, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 4),(2, 5),(6, 8),(7, 9),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(2, 3),(2, 4),(2, 5),(6, 7),(8, 9),(8, 10)],[],[(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(2, 3),(2, 4),(2, 5),(6, 7),(8, 9),(8, 10)]⟩]
theorem R006N032 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [21,21,21,18,18,16,8,8,0,0] [0,0,0,1,1,2,1,1,0,0] [2,2,2,2,2,2,1,1,0,0] := by
  apply leaf _ _ _ _ _ R006N032plans <;> decide +kernel
theorem R006N026 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false,false]] 11 [12,10,10,10,9,9,8,4,4,0,0] [3,1,1,1,1,1,2,1,1,0,0] [3,2,2,2,2,2,2,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,true,true,false,false,false,false],[true,false,false,true,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R006N027,R006N028,R006N029,R006N030,R006N031,R006N032,True.intro⟩
end EFLQuadHallTree
