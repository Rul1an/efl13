module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B201
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R023N024plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 6),(4, 10),(5, 7),(7, 8),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 6),(4, 10),(5, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 6),(4, 7),(5, 10),(7, 8),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 6),(4, 7),(5, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 6),(4, 7),(5, 8),(7, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 6),(4, 7),(5, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 6),(4, 7),(5, 7),(8, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 6),(4, 7),(5, 7),(8, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 6),(4, 5),(7, 8),(7, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 6),(4, 5),(7, 8),(7, 10),(8, 11)]⟩]
theorem R023N024 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[false,false,true,false,false,false,false,false,false]] 9 [40,40,37,32,32,18,16,16,0] [1,1,0,2,2,0,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N024plans <;> decide +kernel
def R023N025plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 4),(5, 10),(6, 7),(7, 8),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 4),(5, 10),(6, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 4),(5, 7),(6, 10),(7, 8),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 4),(5, 7),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 4),(5, 7),(6, 8),(7, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 4),(5, 7),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 4),(5, 7),(6, 7),(8, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 4),(5, 7),(6, 7),(8, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 9),(3, 4),(5, 6),(7, 8),(7, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 9),(3, 4),(5, 6),(7, 8),(7, 10),(8, 11)]⟩]
theorem R023N025 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,36,32,32,18,16,16,0] [0,1,1,2,2,0,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N025plans <;> decide +kernel
theorem R023N016 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false]] 10 [20,20,20,18,16,16,9,8,8,0] [1,1,1,1,2,2,0,1,1,0] [2,2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R023N017,R023N018,R023N024,R023N025,True.intro⟩
def R023N028plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 10),(5, 11),(6, 8),(7, 8)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 10),(5, 11),(6, 8),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 10),(5, 8),(6, 11),(7, 8)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 10),(5, 8),(6, 11),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 10),(5, 8),(6, 8),(7, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 10),(5, 8),(6, 8),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 10),(5, 8),(6, 7),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 10),(5, 8),(6, 7),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 10),(5, 7),(6, 8),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 10),(5, 7),(6, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 10),(5, 6),(7, 8),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 10),(5, 6),(7, 8),(8, 11)]⟩]
theorem R023N028 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false]] 8 [80,72,68,64,34,33,32,0] [1,1,1,2,0,0,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N028plans <;> decide +kernel
def R023N029plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 8),(5, 10),(6, 11),(7, 8)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 8),(5, 10),(6, 11),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 8),(5, 10),(6, 8),(7, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 8),(5, 10),(6, 8),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 8),(5, 10),(6, 7),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 8),(5, 10),(6, 7),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 8),(5, 8),(6, 10),(7, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 8),(5, 8),(6, 10),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 8),(5, 7),(6, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 8),(5, 7),(6, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 8),(5, 6),(7, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 8),(5, 6),(7, 10),(8, 11)]⟩]
theorem R023N029 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false]] 8 [80,72,68,65,34,32,32,0] [1,1,1,1,0,1,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N029plans <;> decide +kernel
def R023N030plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 7),(5, 10),(6, 8),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 7),(5, 10),(6, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 7),(5, 8),(6, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 7),(5, 8),(6, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 7),(5, 6),(8, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 7),(5, 6),(8, 10),(8, 11)]⟩]
theorem R023N030 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,true,false,false,false,false,false]] 8 [80,72,69,64,34,32,32,0] [1,1,0,2,0,1,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N030plans <;> decide +kernel
def R023N031plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 6),(5, 10),(7, 8),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 6),(5, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 6),(5, 8),(7, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 6),(5, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 6),(5, 7),(8, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 6),(5, 7),(8, 10),(8, 11)]⟩]
theorem R023N031 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,true,false,false,false,false,false,false]] 8 [80,73,68,64,34,32,32,0] [1,0,1,2,0,1,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N031plans <;> decide +kernel
def R023N032plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 5),(6, 10),(7, 8),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 5),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 5),(6, 8),(7, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 5),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(2, 7),(3, 9),(4, 5),(6, 7),(8, 10),(8, 11)],[],[(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 7),(3, 9),(4, 5),(6, 7),(8, 10),(8, 11)]⟩]
theorem R023N032 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,72,68,64,34,32,32,0] [0,1,1,2,0,1,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N032plans <;> decide +kernel
end EFLQuadHallTree
