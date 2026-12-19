module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B199
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R023N009plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 6),(3, 7),(4, 7),(5, 10),(6, 8),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 7),(4, 7),(5, 10),(6, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 6),(3, 7),(4, 7),(5, 8),(6, 10),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 7),(4, 7),(5, 8),(6, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 6),(3, 7),(4, 7),(5, 6),(8, 10),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 7),(4, 7),(5, 6),(8, 10),(8, 11)]⟩]
theorem R023N009 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,true,false,false,false,false,false]] 8 [80,68,67,64,40,32,32,0] [1,1,0,2,0,1,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N009plans <;> decide +kernel
def R023N010plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 6),(3, 7),(4, 6),(5, 10),(7, 8),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 7),(4, 6),(5, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 6),(3, 7),(4, 6),(5, 8),(7, 10),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 7),(4, 6),(5, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 6),(3, 7),(4, 6),(5, 7),(8, 10),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 7),(4, 6),(5, 7),(8, 10),(8, 11)]⟩]
theorem R023N010 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false],[false,true,false,false,false,false,false,false]] 8 [80,69,66,64,40,32,32,0] [1,0,1,2,0,1,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N010plans <;> decide +kernel
def R023N011plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 6),(3, 7),(4, 5),(6, 10),(7, 8),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 7),(4, 5),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 6),(3, 7),(4, 5),(6, 8),(7, 10),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 7),(4, 5),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 6),(3, 7),(4, 5),(6, 7),(8, 10),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 7),(4, 5),(6, 7),(8, 10),(8, 11)]⟩]
theorem R023N011 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [81,68,66,64,40,32,32,0] [0,1,1,2,0,1,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N011plans <;> decide +kernel
theorem R023N006 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false]] 9 [40,40,34,33,32,20,16,16,0] [1,1,1,1,2,0,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false],[false,false,true,false,false,false,false,false],[false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R023N007,R023N008,R023N009,R023N010,R023N011,True.intro⟩
def R023N012plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 6),(3, 6),(4, 10),(5, 7),(7, 8),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 6),(4, 10),(5, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 6),(3, 6),(4, 7),(5, 10),(7, 8),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 6),(4, 7),(5, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 6),(3, 6),(4, 7),(5, 8),(7, 10),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 6),(4, 7),(5, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 6),(3, 6),(4, 7),(5, 7),(8, 10),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 6),(4, 7),(5, 7),(8, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 6),(3, 6),(4, 5),(7, 8),(7, 10),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 6),(4, 5),(7, 8),(7, 10),(8, 11)]⟩]
theorem R023N012 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,true,false,false,false,false,false,false]] 9 [40,40,35,32,32,20,16,16,0] [1,1,0,2,2,0,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N012plans <;> decide +kernel
def R023N013plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 6),(3, 4),(5, 10),(6, 7),(7, 8),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 4),(5, 10),(6, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 6),(3, 4),(5, 7),(6, 10),(7, 8),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 4),(5, 7),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 6),(3, 4),(5, 7),(6, 8),(7, 10),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 4),(5, 7),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 6),(3, 4),(5, 7),(6, 7),(8, 10),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 4),(5, 7),(6, 7),(8, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 6),(3, 4),(5, 6),(7, 8),(7, 10),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 6),(3, 4),(5, 6),(7, 8),(7, 10),(8, 11)]⟩]
theorem R023N013 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,34,32,32,20,16,16,0] [0,1,1,2,2,0,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N013plans <;> decide +kernel
theorem R023N004 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false,false]] 10 [20,20,20,17,16,16,10,8,8,0] [1,1,1,1,2,2,0,1,1,0] [2,2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R023N005,R023N006,R023N012,R023N013,True.intro⟩
def R023N014plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 3),(4, 10),(5, 11),(6, 7),(6, 8),(7, 8)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 3),(4, 10),(5, 11),(6, 7),(6, 8),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 3),(4, 10),(5, 6),(6, 7),(7, 8),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 3),(4, 10),(5, 6),(6, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 3),(4, 6),(5, 10),(6, 7),(7, 8),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 3),(4, 6),(5, 10),(6, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 3),(4, 6),(5, 7),(6, 10),(7, 8),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 3),(4, 6),(5, 7),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 3),(4, 6),(5, 7),(6, 8),(7, 10),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 3),(4, 6),(5, 7),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 3),(4, 6),(5, 7),(6, 7),(8, 10),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 3),(4, 6),(5, 7),(6, 7),(8, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 3),(4, 6),(5, 6),(7, 8),(7, 10),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 3),(4, 6),(5, 6),(7, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 3),(4, 5),(6, 7),(6, 10),(7, 8),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 3),(4, 5),(6, 7),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 9),(2, 3),(4, 5),(6, 7),(6, 8),(7, 10),(8, 11)],[],[(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(2, 3),(4, 5),(6, 7),(6, 8),(7, 10),(8, 11)]⟩]
theorem R023N014 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false,false,false]] 10 [21,20,20,16,16,16,10,8,8,0] [0,1,1,2,2,2,0,1,1,0] [2,2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N014plans <;> decide +kernel
end EFLQuadHallTree
