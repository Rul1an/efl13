module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B208
public import EFL13.QuadHallTree.B209
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R027N025plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(3, 8),(4, 9),(5, 10),(6, 7)],[],[(3, 8),(0, 3),(0, 2),(0, 1),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(4, 9),(5, 10),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(3, 8),(4, 9),(5, 6),(7, 10)],[],[(3, 8),(0, 3),(0, 2),(0, 1),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(4, 9),(5, 6),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(3, 8),(4, 6),(5, 9),(7, 10)],[],[(3, 8),(0, 3),(0, 2),(0, 1),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(4, 6),(5, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(3, 8),(4, 5),(6, 9),(7, 10)],[],[(3, 8),(0, 3),(0, 2),(0, 1),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(4, 5),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(3, 6),(4, 8),(5, 9),(7, 10)],[],[(3, 6),(0, 3),(0, 2),(0, 1),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(4, 8),(5, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(3, 4),(5, 8),(6, 9),(7, 10)],[],[(3, 4),(0, 3),(0, 2),(0, 1),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(5, 8),(6, 9),(7, 10)]⟩]
theorem R027N025 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false]] 11 [11,10,10,10,9,9,4,4,4,0,0] [0,1,1,1,1,1,1,1,1,0,0] [2,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R027N025plans <;> decide +kernel
def R027N026plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 8),(4, 9),(5, 6),(6, 7),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(4, 9),(5, 6),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 8),(4, 6),(5, 9),(6, 7),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(4, 6),(5, 9),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 8),(4, 6),(5, 7),(6, 9),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(4, 6),(5, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 8),(4, 6),(5, 6),(7, 9),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(4, 6),(5, 6),(7, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 8),(4, 5),(6, 7),(6, 9),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(4, 5),(6, 7),(6, 9),(7, 10)]⟩]
theorem R027N026 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false]] 11 [11,11,10,10,8,8,5,4,4,0,0] [0,0,1,1,2,2,0,1,1,0,0] [2,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R027N026plans <;> decide +kernel
def R027N027plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(4, 8),(5, 9),(6, 7),(7, 10)],[],[(4, 8),(0, 4),(0, 2),(0, 1),(0, 3),(0, 5),(1, 2),(1, 3),(1, 6),(5, 9),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(4, 8),(5, 7),(6, 9),(7, 10)],[],[(4, 8),(0, 4),(0, 2),(0, 1),(0, 3),(0, 5),(1, 2),(1, 3),(1, 6),(5, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(4, 8),(5, 6),(7, 9),(7, 10)],[],[(4, 8),(0, 4),(0, 2),(0, 1),(0, 3),(0, 5),(1, 2),(1, 3),(1, 6),(5, 6),(7, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(4, 7),(5, 8),(6, 9),(7, 10)],[],[(4, 7),(0, 4),(0, 2),(0, 1),(0, 3),(0, 5),(1, 2),(1, 3),(1, 6),(5, 8),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(4, 6),(5, 8),(7, 9),(7, 10)],[],[(4, 6),(0, 4),(0, 2),(0, 1),(0, 3),(0, 5),(1, 2),(1, 3),(1, 6),(5, 8),(7, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(4, 5),(6, 8),(7, 9),(7, 10)],[],[(4, 5),(0, 4),(0, 2),(0, 1),(0, 3),(0, 5),(1, 2),(1, 3),(1, 6),(6, 8),(7, 9),(7, 10)]⟩]
theorem R027N027 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false]] 11 [11,11,10,10,9,8,4,4,4,0,0] [0,0,1,1,1,2,1,1,1,0,0] [2,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R027N027plans <;> decide +kernel
def R027N028plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(5, 8),(6, 7),(6, 9),(7, 10)],[],[(5, 8),(0, 5),(0, 2),(0, 1),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(6, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(5, 6),(6, 8),(7, 9),(7, 10)],[],[(5, 6),(0, 5),(0, 2),(0, 1),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(6, 8),(7, 9),(7, 10)]⟩]
theorem R027N028 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [11,11,11,10,8,8,4,4,4,0,0] [0,0,0,1,2,2,1,1,1,0,0] [2,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R027N028plans <;> decide +kernel
theorem R027N010 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false]] 12 [9,5,5,5,5,4,4,2,2,2,0,0] [3,1,1,1,1,2,2,1,1,1,0,0] [4,2,2,2,2,2,2,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,true,true,false,false],[false,false,false,false,true,false,true,true,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false],[true,false,false,false,true,false,true,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R027N011,R027N012,R027N017,R027N018,R027N019,R027N025,R027N026,R027N027,R027N028,True.intro⟩
theorem R027N000 : EFLQuadHall.Node [] 13 [5,4,2,2,2,2,2,2,1,1,1,0,0] [5,4,2,2,2,2,2,2,1,1,1,0,0] [5,4,2,2,2,2,2,2,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R027N001,R027N010,True.intro⟩
theorem R027 : EFLQuadHall.rootGood [5,4,2,2,2,2,2,2,1,1,1,0,0] := EFLQuadHall.root R027N000
def R028N001plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(1, 3),(1, 4),(1, 8),(1, 9),(2, 5),(2, 6),(2, 7)],[],[(1, 8),(1, 3),(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(1, 4),(1, 9),(2, 5),(2, 6),(2, 7)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(1, 2),(1, 3),(1, 8),(1, 9),(2, 4),(2, 5),(6, 7)],[],[(1, 8),(1, 2),(1, 3),(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(1, 9),(2, 4),(2, 5),(6, 7)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(1, 2),(1, 3),(1, 4),(1, 8),(2, 5),(2, 6),(7, 9)],[],[(1, 8),(1, 2),(1, 3),(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(1, 4),(2, 5),(2, 6),(7, 9)]⟩]
theorem R028N001 : EFLQuadHall.Node [[false,false,true,true,true,true,true,false,false,false,false,false]] 12 [8,6,5,5,5,5,5,2,2,0,0,0] [4,3,1,1,1,1,1,1,1,0,0,0] [4,3,2,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R028N001plans <;> decide +kernel
end EFLQuadHallTree
