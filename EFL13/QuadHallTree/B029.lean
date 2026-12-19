module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B028
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R005N068plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 6),(3, 7),(4, 7),(5, 10),(6, 8),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 7),(5, 10),(6, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 6),(3, 7),(4, 7),(5, 8),(6, 10),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 7),(5, 8),(6, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 6),(3, 7),(4, 7),(5, 6),(8, 10),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 7),(5, 6),(8, 10),(8, 11)]⟩]
theorem R005N068 : EFLQuadHall.Node [[true,true,true,false,false,false,false,false,true,false,false,false],[false,false,true,true,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,true,false,false,false,false,false]] 8 [72,68,67,64,48,32,32,0] [1,1,0,2,0,1,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N068plans <;> decide +kernel
def R005N069plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 6),(3, 7),(4, 6),(5, 10),(7, 8),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 6),(5, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 6),(3, 7),(4, 6),(5, 8),(7, 10),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 6),(5, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 6),(3, 7),(4, 6),(5, 7),(8, 10),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 6),(5, 7),(8, 10),(8, 11)]⟩]
theorem R005N069 : EFLQuadHall.Node [[true,true,true,false,false,false,false,false,true,false,false,false],[false,false,true,true,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false],[false,true,false,false,false,false,false,false]] 8 [72,69,66,64,48,32,32,0] [1,0,1,2,0,1,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N069plans <;> decide +kernel
def R005N070plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 6),(3, 7),(4, 5),(6, 10),(7, 8),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 5),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 6),(3, 7),(4, 5),(6, 8),(7, 10),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 5),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 6),(3, 7),(4, 5),(6, 7),(8, 10),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 6),(3, 7),(4, 5),(6, 7),(8, 10),(8, 11)]⟩]
theorem R005N070 : EFLQuadHall.Node [[true,true,true,false,false,false,false,false,true,false,false,false],[false,false,true,true,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [73,68,66,64,48,32,32,0] [0,1,1,2,0,1,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N070plans <;> decide +kernel
theorem R005N065 : EFLQuadHall.Node [[true,true,true,false,false,false,false,false,true,false,false,false],[false,false,true,true,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false]] 9 [36,36,34,33,32,24,16,16,0] [1,1,1,1,2,0,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false],[false,false,true,false,false,false,false,false],[false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R005N066,R005N067,R005N068,R005N069,R005N070,True.intro⟩
def R005N071plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 6),(3, 6),(4, 10),(5, 7),(7, 8),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 6),(3, 6),(4, 10),(5, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 6),(3, 6),(4, 7),(5, 10),(7, 8),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 6),(3, 6),(4, 7),(5, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 6),(3, 6),(4, 7),(5, 8),(7, 10),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 6),(3, 6),(4, 7),(5, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 6),(3, 6),(4, 7),(5, 7),(8, 10),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 6),(3, 6),(4, 7),(5, 7),(8, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 6),(3, 6),(4, 5),(7, 8),(7, 10),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 6),(3, 6),(4, 5),(7, 8),(7, 10),(8, 11)]⟩]
theorem R005N071 : EFLQuadHall.Node [[true,true,true,false,false,false,false,false,true,false,false,false],[false,false,true,true,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,true,false,false,false,false,false,false]] 9 [36,36,35,32,32,24,16,16,0] [1,1,0,2,2,0,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N071plans <;> decide +kernel
def R005N072plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 6),(3, 4),(5, 10),(6, 7),(7, 8),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 6),(3, 4),(5, 10),(6, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 6),(3, 4),(5, 7),(6, 10),(7, 8),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 6),(3, 4),(5, 7),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 6),(3, 4),(5, 7),(6, 8),(7, 10),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 6),(3, 4),(5, 7),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 6),(3, 4),(5, 7),(6, 7),(8, 10),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 6),(3, 4),(5, 7),(6, 7),(8, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 6),(3, 4),(5, 6),(7, 8),(7, 10),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 6),(3, 4),(5, 6),(7, 8),(7, 10),(8, 11)]⟩]
theorem R005N072 : EFLQuadHall.Node [[true,true,true,false,false,false,false,false,true,false,false,false],[false,false,true,true,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [37,36,34,32,32,24,16,16,0] [0,1,1,2,2,0,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N072plans <;> decide +kernel
theorem R005N063 : EFLQuadHall.Node [[true,true,true,false,false,false,false,false,true,false,false,false],[false,false,true,true,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false,false]] 10 [20,18,18,17,16,16,12,8,8,0] [1,1,1,1,2,2,0,1,1,0] [2,2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R005N064,R005N065,R005N071,R005N072,True.intro⟩
def R005N073plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 4),(3, 10),(5, 11),(6, 7),(6, 8),(7, 8)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 4),(3, 10),(5, 11),(6, 7),(6, 8),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 4),(3, 10),(5, 6),(6, 7),(7, 8),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 4),(3, 10),(5, 6),(6, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 4),(3, 6),(5, 10),(6, 7),(7, 8),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 4),(3, 6),(5, 10),(6, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 4),(3, 6),(5, 7),(6, 10),(7, 8),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 4),(3, 6),(5, 7),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 4),(3, 6),(5, 7),(6, 8),(7, 10),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 4),(3, 6),(5, 7),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 4),(3, 6),(5, 7),(6, 7),(8, 10),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 4),(3, 6),(5, 7),(6, 7),(8, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 4),(3, 6),(5, 6),(7, 8),(7, 10),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 4),(3, 6),(5, 6),(7, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 4),(3, 5),(6, 7),(6, 10),(7, 8),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 4),(3, 5),(6, 7),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 9),(1, 4),(1, 5),(2, 4),(3, 5),(6, 7),(6, 8),(7, 10),(8, 11)],[],[(0, 9),(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 4),(3, 5),(6, 7),(6, 8),(7, 10),(8, 11)]⟩]
theorem R005N073 : EFLQuadHall.Node [[true,true,true,false,false,false,false,false,true,false,false,false],[false,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,false,false,false,false,false,false]] 10 [20,19,18,16,16,16,12,8,8,0] [1,0,1,2,2,2,0,1,1,0] [2,2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N073plans <;> decide +kernel
end EFLQuadHallTree
