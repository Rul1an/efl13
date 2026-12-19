module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B112
public import EFL13.QuadHallTree.B113
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R012N025 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false]] 12 [9,7,7,7,4,4,4,2,0,0,0,0] [3,2,2,2,2,2,2,1,0,0,0,0] [4,3,3,3,2,2,2,1,0,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,true,false,true,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,true,false,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R012N026,R012N027,R012N028,R012N029,R012N030,R012N031,R012N032,True.intro⟩
theorem R012N000 : EFLQuadHall.Node [] 13 [4,4,3,3,3,2,2,2,1,0,0,0,0] [4,4,3,3,3,2,2,2,1,0,0,0,0] [4,4,3,3,3,2,2,2,1,0,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,true,true,true,true,false,false,false,false],[false,true,false,false,true,true,false,true,false,false,false,false],[false,true,false,false,true,true,true,false,false,false,false,false],[false,true,true,false,true,false,false,true,false,false,false,false],[false,true,true,false,true,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,true,false,false,false,false],[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,true,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,true,false,false,true,false,false,false,false],[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,true,false,false,false,false],[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R012N001,R012N002,R012N003,R012N004,R012N005,R012N006,R012N007,R012N019,R012N020,R012N021,R012N022,R012N023,R012N024,R012N025,True.intro⟩
theorem R012 : EFLQuadHall.rootGood [4,4,3,3,3,2,2,2,1,0,0,0,0] := EFLQuadHall.root R012N000
def R013N000plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 7),(5, 6)],[],[(2, 6),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 5),(3, 7),(4, 7),(5, 6)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 6),(5, 7)],[],[(2, 6),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 5),(3, 7),(4, 6),(5, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 5),(2, 6),(3, 6),(4, 7),(5, 7)],[],[(2, 6),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 4),(1, 5),(3, 6),(4, 7),(5, 7)]⟩]
theorem R013N000 : EFLQuadHall.Node [] 13 [4,4,3,3,3,3,2,2,0,0,0,0,0] [4,4,3,3,3,3,2,2,0,0,0,0,0] [4,4,3,3,3,3,2,2,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R013N000plans <;> decide +kernel
theorem R013 : EFLQuadHall.rootGood [4,4,3,3,3,3,2,2,0,0,0,0,0] := EFLQuadHall.root R013N000
def R014N001plans : List Cert := [
.peel ⟨[(0, 7),(0, 8),(0, 9),(0, 10),(1, 3),(1, 4),(1, 5),(1, 6),(2, 3),(2, 4),(2, 5),(2, 6)],[(1, 6),(2, 5)],[(0, 7),(0, 8),(0, 9),(0, 10),(1, 5),(1, 3),(1, 4),(2, 3),(2, 4),(2, 6)]⟩,
.peel ⟨[(0, 7),(0, 8),(0, 9),(0, 10),(1, 2),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 6),(5, 6)],[],[(0, 7),(0, 8),(0, 9),(0, 10),(5, 6),(1, 5),(1, 3),(1, 2),(1, 4),(2, 3),(2, 4),(2, 6)]⟩]
theorem R014N001 : EFLQuadHall.Node [[false,false,false,false,false,false,true,true,true,true,false,false]] 12 [8,8,4,4,4,4,3,3,3,3,0,0] [4,4,2,2,2,2,0,0,0,0,0,0] [4,4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N001plans <;> decide +kernel
def R014N002plans : List Cert := [
.peel ⟨[(0, 3),(0, 7),(0, 8),(0, 9),(1, 4),(1, 5),(1, 6),(1, 10),(2, 3),(2, 4),(2, 5),(2, 6)],[],[(0, 7),(0, 3),(0, 8),(0, 9),(1, 10),(1, 4),(1, 5),(1, 6),(2, 3),(2, 4),(2, 5),(2, 6)]⟩,
.peel ⟨[(0, 3),(0, 7),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(1, 6),(2, 4),(2, 5),(2, 6),(2, 10)],[],[(0, 7),(0, 3),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(1, 6),(2, 4),(2, 5),(2, 6),(2, 10)]⟩,
.peel ⟨[(0, 3),(0, 7),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(1, 10),(2, 4),(2, 5),(2, 6),(3, 6)],[],[(0, 7),(0, 3),(0, 8),(0, 9),(1, 10),(1, 4),(1, 2),(1, 5),(2, 4),(2, 5),(2, 6),(3, 6)]⟩,
.peel ⟨[(0, 3),(0, 7),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(1, 10),(2, 3),(2, 4),(2, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 8),(0, 9),(1, 10),(1, 4),(1, 2),(1, 5),(2, 3),(2, 4),(2, 6),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 7),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(1, 6),(2, 4),(2, 5),(2, 10),(3, 6)],[],[(0, 7),(0, 3),(0, 8),(0, 9),(2, 10),(2, 4),(1, 2),(1, 4),(1, 5),(1, 6),(2, 5),(3, 6)]⟩,
.peel ⟨[(0, 3),(0, 7),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(1, 6),(2, 4),(2, 5),(2, 6),(3, 10)],[(1, 6),(2, 5)],[(0, 7),(0, 3),(0, 8),(0, 9),(1, 5),(1, 2),(1, 4),(2, 4),(2, 6),(3, 10)]⟩,
.peel ⟨[(0, 3),(0, 7),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(1, 6),(2, 3),(2, 4),(2, 10),(5, 6)],[],[(0, 7),(0, 3),(0, 8),(0, 9),(2, 3),(2, 4),(1, 2),(1, 4),(1, 5),(1, 6),(2, 10),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 7),(0, 8),(0, 9),(1, 2),(1, 4),(1, 5),(1, 6),(2, 3),(2, 4),(2, 5),(6, 10)],[],[(0, 7),(0, 3),(0, 8),(0, 9),(2, 3),(2, 4),(1, 2),(1, 4),(1, 5),(1, 6),(2, 5),(6, 10)]⟩,
.peel ⟨[(0, 3),(0, 7),(0, 8),(0, 9),(1, 2),(1, 3),(1, 4),(1, 10),(2, 4),(2, 5),(2, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 8),(0, 9),(1, 3),(1, 4),(1, 2),(1, 10),(2, 4),(2, 5),(2, 6),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 7),(0, 8),(0, 9),(1, 2),(1, 3),(1, 4),(1, 5),(2, 4),(2, 6),(2, 10),(5, 6)],[],[(0, 7),(0, 3),(0, 8),(0, 9),(1, 3),(1, 4),(1, 2),(1, 5),(2, 4),(2, 6),(2, 10),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 7),(0, 8),(0, 9),(1, 2),(1, 3),(1, 4),(1, 5),(2, 4),(2, 5),(2, 6),(6, 10)],[],[(0, 7),(0, 3),(0, 8),(0, 9),(1, 3),(1, 4),(1, 2),(1, 5),(2, 4),(2, 5),(2, 6),(6, 10)]⟩]
theorem R014N002 : EFLQuadHall.Node [[false,false,true,false,false,false,true,true,true,false,false,false]] 12 [8,8,5,4,4,4,3,3,3,2,0,0] [4,4,1,2,2,2,0,0,0,1,0,0] [4,4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N002plans <;> decide +kernel
def R014N004plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 7),(0, 8),(1, 5),(1, 6),(1, 9),(1, 10),(2, 3),(2, 4),(2, 5),(2, 6)],[],[(0, 7),(0, 3),(0, 4),(0, 8),(1, 9),(1, 5),(1, 6),(1, 10),(2, 3),(2, 4),(2, 5),(2, 6)]⟩]
theorem R014N004 : EFLQuadHall.Node [[false,false,true,true,false,false,true,true,false,false,false,false],[false,false,false,true,true,false,false,true,true,false,false]] 11 [16,10,10,9,9,6,6,5,5,0,0] [4,1,1,1,1,0,0,0,0,0,0] [4,2,2,2,2,1,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R014N004plans <;> decide +kernel
end EFLQuadHallTree
