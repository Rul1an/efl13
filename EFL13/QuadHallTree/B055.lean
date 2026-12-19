module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B054
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R009N067plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 10),(4, 11),(5, 7),(6, 7)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 10),(4, 11),(5, 7),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 10),(4, 7),(5, 11),(6, 7)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 10),(4, 7),(5, 11),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 10),(4, 7),(5, 7),(6, 11)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 10),(4, 7),(5, 7),(6, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 10),(4, 7),(5, 6),(7, 11)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 10),(4, 7),(5, 6),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 10),(4, 6),(5, 7),(7, 11)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 10),(4, 6),(5, 7),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 10),(4, 5),(6, 7),(7, 11)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 10),(4, 5),(6, 7),(7, 11)]⟩]
theorem R009N067 : EFLQuadHall.Node [[true,true,false,false,false,false,false,true,true,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false]] 9 [36,36,34,32,24,24,17,16,0] [1,1,1,2,0,0,0,1,0] [2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R009N067plans <;> decide +kernel
def R009N068plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 10),(5, 11),(6, 7)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 10),(5, 11),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 10),(5, 7),(6, 11)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 10),(5, 7),(6, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 10),(5, 6),(7, 11)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 10),(5, 6),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 7),(5, 10),(6, 11)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 7),(5, 10),(6, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 6),(5, 10),(7, 11)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 6),(5, 10),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 5),(6, 10),(7, 11)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 5),(6, 10),(7, 11)]⟩]
theorem R009N068 : EFLQuadHall.Node [[true,true,false,false,false,false,false,true,true,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false]] 9 [36,36,34,33,24,24,16,16,0] [1,1,1,1,0,0,1,1,0] [2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R009N068plans <;> decide +kernel
def R009N069plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 6),(4, 10),(5, 7),(7, 11)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 6),(4, 10),(5, 7),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 6),(4, 7),(5, 10),(7, 11)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 6),(4, 7),(5, 10),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 6),(4, 5),(7, 10),(7, 11)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 6),(4, 5),(7, 10),(7, 11)]⟩]
theorem R009N069 : EFLQuadHall.Node [[true,true,false,false,false,false,false,true,true,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,true,false,false,false,false,false,false]] 9 [36,36,35,32,24,24,16,16,0] [1,1,0,2,0,0,1,1,0] [2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R009N069plans <;> decide +kernel
def R009N070plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 4),(5, 10),(6, 7),(7, 11)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 4),(5, 10),(6, 7),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 4),(5, 7),(6, 10),(7, 11)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 4),(5, 7),(6, 10),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 4),(5, 6),(7, 10),(7, 11)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 6),(3, 4),(5, 6),(7, 10),(7, 11)]⟩]
theorem R009N070 : EFLQuadHall.Node [[true,true,false,false,false,false,false,true,true,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [37,36,34,32,24,24,16,16,0] [0,1,1,2,0,0,1,1,0] [2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R009N070plans <;> decide +kernel
theorem R009N066 : EFLQuadHall.Node [[true,true,false,false,false,false,false,true,true,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false,false]] 10 [18,18,18,17,16,12,12,8,8,0] [1,1,1,1,2,0,0,1,1,0] [2,2,2,2,2,1,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R009N067,R009N068,R009N069,R009N070,True.intro⟩
def R009N071plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 3),(4, 10),(5, 6),(6, 7),(7, 11)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 3),(4, 10),(5, 6),(6, 7),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 3),(4, 6),(5, 10),(6, 7),(7, 11)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 3),(4, 6),(5, 10),(6, 7),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 3),(4, 6),(5, 7),(6, 10),(7, 11)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 3),(4, 6),(5, 7),(6, 10),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 3),(4, 6),(5, 6),(7, 10),(7, 11)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 3),(4, 6),(5, 6),(7, 10),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 3),(1, 4),(1, 5),(2, 3),(4, 5),(6, 7),(6, 10),(7, 11)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 3),(1, 4),(1, 5),(2, 3),(4, 5),(6, 7),(6, 10),(7, 11)]⟩]
theorem R009N071 : EFLQuadHall.Node [[true,true,false,false,false,false,false,true,true,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false]] 10 [19,18,18,16,16,12,12,8,8,0] [0,1,1,2,2,0,0,1,1,0] [2,2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R009N071plans <;> decide +kernel
theorem R009N064 : EFLQuadHall.Node [[true,true,false,false,false,false,false,true,true,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [10,9,9,9,8,8,6,6,4,4,0] [1,1,1,1,2,2,0,0,1,1,0] [2,2,2,2,2,2,1,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R009N065,R009N066,R009N071,True.intro⟩
def R009N072plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 8),(0, 9),(1, 2),(1, 10),(1, 11),(3, 4),(3, 5),(4, 6),(5, 7),(6, 7)],[],[(0, 8),(0, 2),(0, 1),(0, 9),(1, 2),(1, 10),(1, 11),(3, 4),(3, 5),(4, 6),(5, 7),(6, 7)]⟩]
theorem R009N072 : EFLQuadHall.Node [[true,true,false,false,false,false,false,true,true,false,false,false],[true,false,false,false,false,false,false,false,true,true,false]] 11 [11,8,8,8,8,8,6,6,5,5,0] [0,2,2,2,2,2,0,0,0,0,0] [2,2,2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R009N072plans <;> decide +kernel
end EFLQuadHallTree
