module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B013
public import EFL13.QuadHallTree.B016
public import EFL13.QuadHallTree.B018
public import EFL13.QuadHallTree.B019
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R004N049 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false,false,false]] 11 [10,10,10,9,8,8,8,4,4,4,4] [1,1,1,1,2,2,2,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R004N050,R004N055,R004N061,R004N062,True.intro⟩
def R004N065plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 9),(4, 10),(5, 11),(5, 12),(6, 7),(6, 8),(7, 8)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 9),(4, 10),(5, 11),(5, 12),(6, 7),(6, 8),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 9),(4, 10),(5, 6),(5, 11),(6, 7),(7, 8),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 9),(4, 10),(5, 6),(5, 11),(6, 7),(7, 8),(8, 12)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 9),(4, 10),(5, 6),(5, 7),(6, 11),(7, 8),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 9),(4, 10),(5, 6),(5, 7),(6, 11),(7, 8),(8, 12)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 9),(4, 10),(5, 6),(5, 7),(6, 8),(7, 11),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 9),(4, 10),(5, 6),(5, 7),(6, 8),(7, 11),(8, 12)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 9),(4, 10),(5, 6),(5, 7),(6, 7),(8, 11),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 9),(4, 10),(5, 6),(5, 7),(6, 7),(8, 11),(8, 12)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 9),(4, 5),(5, 10),(6, 7),(6, 11),(7, 8),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 9),(4, 5),(5, 10),(6, 7),(6, 11),(7, 8),(8, 12)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 9),(4, 5),(5, 10),(6, 7),(6, 8),(7, 11),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 9),(4, 5),(5, 10),(6, 7),(6, 8),(7, 11),(8, 12)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 9),(4, 5),(5, 6),(6, 10),(7, 8),(7, 11),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 9),(4, 5),(5, 6),(6, 10),(7, 8),(7, 11),(8, 12)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 9),(4, 5),(5, 6),(6, 7),(7, 10),(8, 11),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 9),(4, 5),(5, 6),(6, 7),(7, 10),(8, 11),(8, 12)]⟩]
theorem R004N065 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false]] 9 [40,32,32,32,32,17,16,16,16] [1,2,2,2,2,0,1,1,1] [2,2,2,2,2,1,1,1,1] := by
  apply leaf _ _ _ _ _ R004N065plans <;> decide +kernel
def R004N066plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 5),(4, 9),(5, 10),(6, 7),(6, 11),(7, 8),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 5),(4, 9),(5, 10),(6, 7),(6, 11),(7, 8),(8, 12)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 5),(4, 9),(5, 10),(6, 7),(6, 8),(7, 11),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 5),(4, 9),(5, 10),(6, 7),(6, 8),(7, 11),(8, 12)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 5),(4, 9),(5, 6),(6, 10),(7, 8),(7, 11),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 5),(4, 9),(5, 6),(6, 10),(7, 8),(7, 11),(8, 12)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 5),(4, 9),(5, 6),(6, 7),(7, 10),(8, 11),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 5),(4, 9),(5, 6),(6, 7),(7, 10),(8, 11),(8, 12)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 5),(4, 6),(5, 9),(6, 10),(7, 8),(7, 11),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 5),(4, 6),(5, 9),(6, 10),(7, 8),(7, 11),(8, 12)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 5),(4, 6),(5, 9),(6, 7),(7, 10),(8, 11),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 5),(4, 6),(5, 9),(6, 7),(7, 10),(8, 11),(8, 12)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 5),(4, 6),(5, 7),(6, 9),(7, 10),(8, 11),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 5),(4, 6),(5, 7),(6, 9),(7, 10),(8, 11),(8, 12)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 5),(4, 6),(5, 6),(7, 9),(7, 10),(8, 11),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 5),(4, 6),(5, 6),(7, 9),(7, 10),(8, 11),(8, 12)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 5),(4, 5),(6, 9),(6, 10),(7, 8),(7, 11),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 5),(4, 5),(6, 9),(6, 10),(7, 8),(7, 11),(8, 12)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 5),(4, 5),(6, 7),(6, 9),(7, 10),(8, 11),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 5),(4, 5),(6, 7),(6, 9),(7, 10),(8, 11),(8, 12)]⟩]
theorem R004N066 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,true,false,false,false,false,false,false,false]] 9 [40,33,32,32,32,16,16,16,16] [1,1,2,2,2,1,1,1,1] [2,2,2,2,2,1,1,1,1] := by
  apply leaf _ _ _ _ _ R004N066plans <;> decide +kernel
def R004N067plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 4),(5, 9),(5, 10),(6, 7),(6, 11),(7, 8),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 4),(5, 9),(5, 10),(6, 7),(6, 11),(7, 8),(8, 12)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 4),(5, 9),(5, 10),(6, 7),(6, 8),(7, 11),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 4),(5, 9),(5, 10),(6, 7),(6, 8),(7, 11),(8, 12)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 4),(5, 6),(5, 9),(6, 10),(7, 8),(7, 11),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 4),(5, 6),(5, 9),(6, 10),(7, 8),(7, 11),(8, 12)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 4),(5, 6),(5, 9),(6, 7),(7, 10),(8, 11),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 4),(5, 6),(5, 9),(6, 7),(7, 10),(8, 11),(8, 12)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(3, 4),(5, 6),(5, 7),(6, 9),(7, 10),(8, 11),(8, 12)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(3, 4),(5, 6),(5, 7),(6, 9),(7, 10),(8, 11),(8, 12)]⟩]
theorem R004N067 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,32,32,32,32,16,16,16,16] [0,2,2,2,2,1,1,1,1] [2,2,2,2,2,1,1,1,1] := by
  apply leaf _ _ _ _ _ R004N067plans <;> decide +kernel
theorem R004N064 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false]] 10 [20,20,16,16,16,16,8,8,8,8] [1,1,2,2,2,2,1,1,1,1] [2,2,2,2,2,2,1,1,1,1] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,false,false,false],[false,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R004N065,R004N066,R004N067,True.intro⟩
theorem R004N063 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false]] 11 [11,10,10,8,8,8,8,4,4,4,4] [0,1,1,2,2,2,2,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R004N064,True.intro⟩
theorem R004N037 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false]] 12 [5,5,5,5,4,4,4,4,2,2,2,2] [1,1,1,1,2,2,2,2,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R004N038,R004N049,R004N063,True.intro⟩
theorem R004N000 : EFLQuadHall.Node [] 13 [4,2,2,2,2,2,2,2,2,1,1,1,1] [4,2,2,2,2,2,2,2,2,1,1,1,1] [4,2,2,2,2,2,2,2,2,1,1,1,1] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,true,true,true,true],[true,false,false,false,false,false,false,false,true,true,true,false],[true,true,false,false,false,false,false,false,true,true,false,false],[true,true,true,false,false,false,false,false,true,false,false,false],[true,true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R004N001,R004N002,R004N003,R004N013,R004N037,True.intro⟩
end EFLQuadHallTree
