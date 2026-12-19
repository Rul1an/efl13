module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B223
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R056N026plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 9),(2, 6),(3, 4),(5, 10),(6, 7),(7, 11)],[(0, 5)],[(0, 8),(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(2, 6),(3, 4),(5, 10),(6, 7),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 9),(2, 6),(3, 4),(5, 7),(6, 10),(7, 11)],[(0, 5)],[(0, 8),(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(2, 6),(3, 4),(5, 7),(6, 10),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 9),(2, 6),(3, 4),(5, 6),(7, 10),(7, 11)],[(0, 5)],[(0, 8),(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(2, 6),(3, 4),(5, 6),(7, 10),(7, 11)]⟩]
theorem R056N026 : EFLQuadHall.Node [[true,true,true,true,true,false,false,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,34,32,24,20,16,16,0] [0,1,1,2,0,0,1,1,0] [2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R056N026plans <;> decide +kernel
theorem R056N022 : EFLQuadHall.Node [[true,true,true,true,true,false,false,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false,false]] 10 [20,20,20,17,16,12,10,8,8,0] [1,1,1,1,2,0,0,1,1,0] [2,2,2,2,2,1,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R056N023,R056N024,R056N025,R056N026,True.intro⟩
def R056N027plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 9),(2, 3),(4, 10),(5, 6),(6, 7),(7, 11)],[(0, 5)],[(0, 8),(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(2, 3),(4, 10),(5, 6),(6, 7),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 9),(2, 3),(4, 6),(5, 10),(6, 7),(7, 11)],[(0, 5)],[(0, 8),(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(2, 3),(4, 6),(5, 10),(6, 7),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 9),(2, 3),(4, 6),(5, 7),(6, 10),(7, 11)],[(0, 5)],[(0, 8),(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(2, 3),(4, 6),(5, 7),(6, 10),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 9),(2, 3),(4, 6),(5, 6),(7, 10),(7, 11)],[(0, 5)],[(0, 8),(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(2, 3),(4, 6),(5, 6),(7, 10),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 9),(2, 3),(4, 5),(6, 7),(6, 10),(7, 11)],[(0, 5)],[(0, 8),(1, 9),(0, 1),(0, 2),(0, 3),(0, 4),(2, 3),(4, 5),(6, 7),(6, 10),(7, 11)]⟩]
theorem R056N027 : EFLQuadHall.Node [[true,true,true,true,true,false,false,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false,false,false]] 10 [21,20,20,16,16,12,10,8,8,0] [0,1,1,2,2,0,0,1,1,0] [2,2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R056N027plans <;> decide +kernel
theorem R056N020 : EFLQuadHall.Node [[true,true,true,true,true,false,false,true,false,false,false,false],[false,false,false,false,false,false,false,true,false,false,false]] 11 [10,10,10,10,8,8,6,5,4,4,0] [1,1,1,1,2,2,0,0,1,1,0] [2,2,2,2,2,2,1,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R056N021,R056N022,R056N027,True.intro⟩
def R056N030plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(2, 9),(3, 10),(4, 11),(5, 7),(6, 7)],[(0, 5)],[(0, 8),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(2, 9),(3, 10),(4, 11),(5, 7),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(2, 9),(3, 10),(4, 7),(5, 11),(6, 7)],[(0, 5)],[(0, 8),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(2, 9),(3, 10),(4, 7),(5, 11),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(2, 9),(3, 10),(4, 7),(5, 7),(6, 11)],[(0, 5)],[(0, 8),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(2, 9),(3, 10),(4, 7),(5, 7),(6, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(2, 9),(3, 10),(4, 7),(5, 6),(7, 11)],[(0, 5)],[(0, 8),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(2, 9),(3, 10),(4, 7),(5, 6),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(2, 9),(3, 10),(4, 6),(5, 7),(7, 11)],[(0, 5)],[(0, 8),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(2, 9),(3, 10),(4, 6),(5, 7),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(2, 9),(3, 10),(4, 5),(6, 7),(7, 11)],[(0, 5)],[(0, 8),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(2, 9),(3, 10),(4, 5),(6, 7),(7, 11)]⟩]
theorem R056N030 : EFLQuadHall.Node [[true,true,true,true,true,false,false,true,false,false,false,false],[false,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,true,false,false]] 9 [40,40,36,32,24,18,17,16,0] [1,1,1,2,0,0,0,1,0] [2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R056N030plans <;> decide +kernel
def R056N031plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(2, 9),(3, 7),(4, 10),(5, 11),(6, 7)],[(0, 5)],[(0, 8),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(2, 9),(3, 7),(4, 10),(5, 11),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(2, 9),(3, 7),(4, 10),(5, 7),(6, 11)],[(0, 5)],[(0, 8),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(2, 9),(3, 7),(4, 10),(5, 7),(6, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(2, 9),(3, 7),(4, 10),(5, 6),(7, 11)],[(0, 5)],[(0, 8),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(2, 9),(3, 7),(4, 10),(5, 6),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(2, 9),(3, 7),(4, 7),(5, 10),(6, 11)],[(0, 5)],[(0, 8),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(2, 9),(3, 7),(4, 7),(5, 10),(6, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(2, 9),(3, 7),(4, 6),(5, 10),(7, 11)],[(0, 5)],[(0, 8),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(2, 9),(3, 7),(4, 6),(5, 10),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(2, 9),(3, 7),(4, 5),(6, 10),(7, 11)],[(0, 5)],[(0, 8),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(2, 9),(3, 7),(4, 5),(6, 10),(7, 11)]⟩]
theorem R056N031 : EFLQuadHall.Node [[true,true,true,true,true,false,false,true,false,false,false,false],[false,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false]] 9 [40,40,36,33,24,18,16,16,0] [1,1,1,1,0,0,1,1,0] [2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R056N031plans <;> decide +kernel
def R056N032plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(2, 9),(3, 6),(4, 10),(5, 7),(7, 11)],[(0, 5)],[(0, 8),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(2, 9),(3, 6),(4, 10),(5, 7),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(2, 9),(3, 6),(4, 7),(5, 10),(7, 11)],[(0, 5)],[(0, 8),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(2, 9),(3, 6),(4, 7),(5, 10),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(2, 9),(3, 6),(4, 5),(7, 10),(7, 11)],[(0, 5)],[(0, 8),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(2, 9),(3, 6),(4, 5),(7, 10),(7, 11)]⟩]
theorem R056N032 : EFLQuadHall.Node [[true,true,true,true,true,false,false,true,false,false,false,false],[false,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[false,false,true,false,false,false,false,false,false]] 9 [40,40,37,32,24,18,16,16,0] [1,1,0,2,0,0,1,1,0] [2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R056N032plans <;> decide +kernel
def R056N033plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(2, 9),(3, 4),(5, 10),(6, 7),(7, 11)],[(0, 5)],[(0, 8),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(2, 9),(3, 4),(5, 10),(6, 7),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(2, 9),(3, 4),(5, 7),(6, 10),(7, 11)],[(0, 5)],[(0, 8),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(2, 9),(3, 4),(5, 7),(6, 10),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 8),(1, 6),(2, 9),(3, 4),(5, 6),(7, 10),(7, 11)],[(0, 5)],[(0, 8),(1, 6),(0, 1),(0, 2),(0, 3),(0, 4),(2, 9),(3, 4),(5, 6),(7, 10),(7, 11)]⟩]
theorem R056N033 : EFLQuadHall.Node [[true,true,true,true,true,false,false,true,false,false,false,false],[false,false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,36,32,24,18,16,16,0] [0,1,1,2,0,0,1,1,0] [2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R056N033plans <;> decide +kernel
end EFLQuadHallTree
