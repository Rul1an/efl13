module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B084
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R010N185plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 6),(3, 7),(4, 9),(5, 10),(6, 7)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 6),(3, 7),(4, 9),(5, 10),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 6),(3, 7),(4, 9),(5, 7),(6, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 6),(3, 7),(4, 9),(5, 7),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 6),(3, 7),(4, 9),(5, 6),(7, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 6),(3, 7),(4, 9),(5, 6),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 6),(3, 7),(4, 7),(5, 9),(6, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 6),(3, 7),(4, 7),(5, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 6),(3, 7),(4, 6),(5, 9),(7, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 6),(3, 7),(4, 6),(5, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 6),(3, 7),(4, 5),(6, 9),(7, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 6),(3, 7),(4, 5),(6, 9),(7, 10)]⟩]
theorem R010N185 : EFLQuadHall.Node [[true,true,true,false,false,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false]] 9 [36,36,34,33,24,16,16,0,0] [1,1,1,1,0,1,1,0,0] [2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N185plans <;> decide +kernel
def R010N186plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 6),(3, 6),(4, 9),(5, 7),(7, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 6),(3, 6),(4, 9),(5, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 6),(3, 6),(4, 7),(5, 9),(7, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 6),(3, 6),(4, 7),(5, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 6),(3, 6),(4, 5),(7, 9),(7, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 6),(3, 6),(4, 5),(7, 9),(7, 10)]⟩]
theorem R010N186 : EFLQuadHall.Node [[true,true,true,false,false,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,true,false,false,false,false,false,false]] 9 [36,36,35,32,24,16,16,0,0] [1,1,0,2,0,1,1,0,0] [2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N186plans <;> decide +kernel
def R010N187plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 6),(3, 4),(5, 9),(6, 7),(7, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 6),(3, 4),(5, 9),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 6),(3, 4),(5, 7),(6, 9),(7, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 6),(3, 4),(5, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 6),(3, 4),(5, 6),(7, 9),(7, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 6),(3, 4),(5, 6),(7, 9),(7, 10)]⟩]
theorem R010N187 : EFLQuadHall.Node [[true,true,true,false,false,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [37,36,34,32,24,16,16,0,0] [0,1,1,2,0,1,1,0,0] [2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N187plans <;> decide +kernel
theorem R010N183 : EFLQuadHall.Node [[true,true,true,false,false,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false,false]] 10 [20,18,18,17,16,12,8,8,0,0] [1,1,1,1,2,0,1,1,0,0] [2,2,2,2,2,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R010N184,R010N185,R010N186,R010N187,True.intro⟩
def R010N188plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 4),(3, 9),(5, 6),(6, 7),(7, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 4),(3, 9),(5, 6),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 4),(3, 6),(5, 9),(6, 7),(7, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 4),(3, 6),(5, 9),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 4),(3, 6),(5, 7),(6, 9),(7, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 4),(3, 6),(5, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 4),(3, 6),(5, 6),(7, 9),(7, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 4),(3, 6),(5, 6),(7, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 4),(3, 5),(6, 7),(6, 9),(7, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 4),(3, 5),(6, 7),(6, 9),(7, 10)]⟩]
theorem R010N188 : EFLQuadHall.Node [[true,true,true,false,false,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,false,false,false,false,false,false]] 10 [20,19,18,16,16,12,8,8,0,0] [1,0,1,2,2,0,1,1,0,0] [2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N188plans <;> decide +kernel
def R010N189plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 3),(4, 9),(5, 6),(6, 7),(7, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 3),(4, 9),(5, 6),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 3),(4, 6),(5, 9),(6, 7),(7, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 3),(4, 6),(5, 9),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 3),(4, 6),(5, 7),(6, 9),(7, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 3),(4, 6),(5, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 3),(4, 6),(5, 6),(7, 9),(7, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 3),(4, 6),(5, 6),(7, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 5),(2, 3),(4, 5),(6, 7),(6, 9),(7, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 3),(4, 5),(6, 7),(6, 9),(7, 10)]⟩]
theorem R010N189 : EFLQuadHall.Node [[true,true,true,false,false,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false]] 10 [21,18,18,16,16,12,8,8,0,0] [0,1,1,2,2,0,1,1,0,0] [2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N189plans <;> decide +kernel
theorem R010N182 : EFLQuadHall.Node [[true,true,true,false,false,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [15,10,9,9,8,8,6,4,4,0,0] [1,1,1,1,2,2,0,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,false,false,false,false,false,false],[false,true,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R010N183,R010N188,R010N189,True.intro⟩
def R010N190plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 3),(1, 9),(2, 4),(4, 10),(5, 6),(5, 7),(6, 7)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 3),(1, 9),(2, 4),(4, 10),(5, 6),(5, 7),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 8),(1, 2),(1, 3),(1, 9),(2, 4),(4, 5),(5, 6),(6, 7),(7, 10)],[],[(0, 8),(0, 2),(0, 1),(0, 3),(1, 2),(1, 3),(1, 9),(2, 4),(4, 5),(5, 6),(6, 7),(7, 10)]⟩]
theorem R010N190 : EFLQuadHall.Node [[true,true,true,false,false,false,false,true,false,false,false,false],[true,true,false,false,false,false,false,true,false,false,false]] 11 [15,11,8,8,8,8,6,5,4,0,0] [1,0,2,2,2,2,0,0,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N190plans <;> decide +kernel
end EFLQuadHallTree
