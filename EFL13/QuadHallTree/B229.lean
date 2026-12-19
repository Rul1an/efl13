module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B228
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R057N020plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 2),(1, 6),(3, 6),(4, 9),(5, 7),(7, 10)],[],[(1, 2),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(3, 6),(4, 9),(5, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 2),(1, 6),(3, 6),(4, 7),(5, 9),(7, 10)],[],[(1, 2),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(3, 6),(4, 7),(5, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 2),(1, 6),(3, 6),(4, 5),(7, 9),(7, 10)],[],[(1, 2),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(3, 6),(4, 5),(7, 9),(7, 10)]⟩]
theorem R057N020 : EFLQuadHall.Node [[true,true,true,true,true,false,false,true,false,false,false,false],[true,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,true,false,false,false,false,false,false]] 9 [40,40,37,32,24,16,16,0,0] [1,1,0,2,0,1,1,0,0] [2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R057N020plans <;> decide +kernel
def R057N021plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 2),(1, 6),(3, 4),(5, 9),(6, 7),(7, 10)],[],[(1, 2),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(3, 4),(5, 9),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 2),(1, 6),(3, 4),(5, 7),(6, 9),(7, 10)],[],[(1, 2),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(3, 4),(5, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 2),(1, 6),(3, 4),(5, 6),(7, 9),(7, 10)],[],[(1, 2),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(3, 4),(5, 6),(7, 9),(7, 10)]⟩]
theorem R057N021 : EFLQuadHall.Node [[true,true,true,true,true,false,false,true,false,false,false,false],[true,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,36,32,24,16,16,0,0] [0,1,1,2,0,1,1,0,0] [2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R057N021plans <;> decide +kernel
theorem R057N017 : EFLQuadHall.Node [[true,true,true,true,true,false,false,true,false,false,false,false],[true,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false]] 10 [20,20,20,18,16,12,8,8,0,0] [1,1,1,1,2,0,1,1,0,0] [2,2,2,2,2,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R057N018,R057N019,R057N020,R057N021,True.intro⟩
theorem R057N016 : EFLQuadHall.Node [[true,true,true,true,true,false,false,true,false,false,false,false],[true,false,false,false,true,false,false,false,false,false,false]] 11 [11,10,10,10,9,8,6,4,4,0,0] [0,1,1,1,1,2,0,1,1,0,0] [2,2,2,2,2,2,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R057N017,True.intro⟩
def R057N022plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(4, 9),(5, 6),(6, 7),(7, 10)],[],[(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(4, 9),(5, 6),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(4, 6),(5, 9),(6, 7),(7, 10)],[],[(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(4, 6),(5, 9),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(4, 6),(5, 7),(6, 9),(7, 10)],[],[(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(4, 6),(5, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(4, 6),(5, 6),(7, 9),(7, 10)],[],[(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(4, 6),(5, 6),(7, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 2),(1, 3),(4, 5),(6, 7),(6, 9),(7, 10)],[],[(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(4, 5),(6, 7),(6, 9),(7, 10)]⟩]
theorem R057N022 : EFLQuadHall.Node [[true,true,true,true,true,false,false,true,false,false,false,false],[true,true,false,false,false,false,false,false,false,false,false]] 11 [11,11,10,10,8,8,6,4,4,0,0] [0,0,1,1,2,2,0,1,1,0,0] [2,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R057N022plans <;> decide +kernel
theorem R057N014 : EFLQuadHall.Node [[true,true,true,true,true,false,false,true,false,false,false,false]] 12 [7,5,5,5,5,4,4,3,2,2,0,0] [2,1,1,1,1,2,2,0,1,1,0,0] [3,2,2,2,2,2,2,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R057N015,R057N016,R057N022,True.intro⟩
def R057N023plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 7),(3, 8),(4, 9),(5, 10),(6, 7)],[],[(1, 2),(1, 7),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(3, 8),(4, 9),(5, 10),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 7),(3, 8),(4, 9),(5, 7),(6, 10)],[],[(1, 2),(1, 7),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(3, 8),(4, 9),(5, 7),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 7),(3, 8),(4, 9),(5, 6),(7, 10)],[],[(1, 2),(1, 7),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(3, 8),(4, 9),(5, 6),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 7),(3, 8),(4, 7),(5, 9),(6, 10)],[],[(1, 2),(1, 7),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(3, 8),(4, 7),(5, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 7),(3, 8),(4, 5),(6, 9),(7, 10)],[],[(1, 2),(1, 7),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(3, 8),(4, 5),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 7),(3, 7),(4, 8),(5, 9),(6, 10)],[],[(1, 2),(1, 7),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(3, 7),(4, 8),(5, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 7),(3, 4),(5, 8),(6, 9),(7, 10)],[],[(1, 2),(1, 7),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(3, 4),(5, 8),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(4, 8),(5, 9),(6, 7),(7, 10)],[],[(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(4, 8),(5, 9),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(4, 8),(5, 7),(6, 9),(7, 10)],[],[(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(4, 8),(5, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(4, 8),(5, 6),(7, 9),(7, 10)],[],[(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(4, 8),(5, 6),(7, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(4, 7),(5, 8),(6, 9),(7, 10)],[],[(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(4, 7),(5, 8),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(4, 5),(6, 8),(7, 9),(7, 10)],[],[(1, 2),(1, 3),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(4, 5),(6, 8),(7, 9),(7, 10)]⟩]
theorem R057N023 : EFLQuadHall.Node [[true,true,true,true,true,true,false,false,false,false,false,false]] 12 [7,5,5,5,5,5,4,2,2,2,0,0] [2,1,1,1,1,1,2,1,1,1,0,0] [3,2,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R057N023plans <;> decide +kernel
theorem R057N000 : EFLQuadHall.Node [] 13 [6,3,2,2,2,2,2,2,1,1,1,0,0] [6,3,2,2,2,2,2,2,1,1,1,0,0] [6,3,2,2,2,2,2,2,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,true,true,true,false,false,false,true,true,true,false,false],[false,true,true,true,true,false,false,true,true,false,false,false],[false,true,true,true,true,true,false,true,false,false,false,false],[false,true,true,true,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,true,true,true,false,false],[true,true,true,true,false,false,false,true,true,false,false,false],[true,true,true,true,true,false,false,true,false,false,false,false],[true,true,true,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R057N001,R057N002,R057N003,R057N004,R057N005,R057N006,R057N014,R057N023,True.intro⟩
end EFLQuadHallTree
