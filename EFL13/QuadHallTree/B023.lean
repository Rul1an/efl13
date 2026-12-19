module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B022
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R005N019plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 10),(3, 5),(4, 11),(6, 8),(7, 8)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 10),(3, 5),(4, 11),(6, 8),(7, 8)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 10),(3, 5),(4, 8),(6, 11),(7, 8)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 10),(3, 5),(4, 8),(6, 11),(7, 8)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 10),(3, 5),(4, 8),(6, 8),(7, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 10),(3, 5),(4, 8),(6, 8),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 10),(3, 5),(4, 8),(6, 7),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 10),(3, 5),(4, 8),(6, 7),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 10),(3, 5),(4, 6),(7, 8),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 10),(3, 5),(4, 6),(7, 8),(8, 11)]⟩]
theorem R005N019 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,true,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,false,false,true,false,false],[false,true,false,false,false,false,false,false,false]] 9 [40,37,36,36,32,24,18,16,0] [1,0,1,1,2,0,0,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N019plans <;> decide +kernel
def R005N020plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 10),(3, 4),(5, 11),(6, 8),(7, 8)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 10),(3, 4),(5, 11),(6, 8),(7, 8)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 10),(3, 4),(5, 8),(6, 11),(7, 8)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 10),(3, 4),(5, 8),(6, 11),(7, 8)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 10),(3, 4),(5, 8),(6, 8),(7, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 10),(3, 4),(5, 8),(6, 8),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 10),(3, 4),(5, 8),(6, 7),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 10),(3, 4),(5, 8),(6, 7),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 10),(3, 4),(5, 6),(7, 8),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 10),(3, 4),(5, 6),(7, 8),(8, 11)]⟩]
theorem R005N020 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,true,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,false,false,true,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,36,36,36,32,24,18,16,0] [0,1,1,1,2,0,0,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N020plans <;> decide +kernel
theorem R005N016 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,true,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,false,false,true,false,false]] 10 [20,20,18,18,18,16,12,9,8,0] [1,1,1,1,1,2,0,0,1,0] [2,2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,false,true,false],[false,false,false,false,true,false,false,false,false],[false,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R005N017,R005N018,R005N019,R005N020,True.intro⟩
def R005N022plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 8),(3, 10),(4, 11),(5, 8),(6, 7)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 10),(4, 11),(5, 8),(6, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 8),(3, 10),(4, 11),(5, 6),(7, 8)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 10),(4, 11),(5, 6),(7, 8)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 8),(3, 10),(4, 8),(5, 11),(6, 7)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 10),(4, 8),(5, 11),(6, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 8),(3, 10),(4, 8),(5, 6),(7, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 10),(4, 8),(5, 6),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 8),(3, 10),(4, 5),(6, 11),(7, 8)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 10),(4, 5),(6, 11),(7, 8)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 8),(3, 10),(4, 5),(6, 8),(7, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 10),(4, 5),(6, 8),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 8),(3, 10),(4, 5),(6, 7),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 10),(4, 5),(6, 7),(8, 11)]⟩]
theorem R005N022 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,true,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,false,true,false,false]] 9 [40,36,36,36,34,24,17,16,0] [1,1,1,1,1,0,0,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N022plans <;> decide +kernel
def R005N023plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 8),(3, 8),(4, 10),(5, 11),(6, 7)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 8),(4, 10),(5, 11),(6, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 8),(3, 8),(4, 10),(5, 6),(7, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 8),(4, 10),(5, 6),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 8),(3, 8),(4, 5),(6, 10),(7, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 8),(4, 5),(6, 10),(7, 11)]⟩]
theorem R005N023 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,true,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,false,false,false,true,false,false,false,false]] 9 [40,36,36,36,35,24,16,16,0] [1,1,1,1,0,0,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N023plans <;> decide +kernel
def R005N024plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 8),(3, 5),(4, 10),(6, 11),(7, 8)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 5),(4, 10),(6, 11),(7, 8)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 8),(3, 5),(4, 10),(6, 8),(7, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 5),(4, 10),(6, 8),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 8),(3, 5),(4, 10),(6, 7),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 5),(4, 10),(6, 7),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 8),(3, 5),(4, 8),(6, 10),(7, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 5),(4, 8),(6, 10),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 8),(3, 5),(4, 6),(7, 10),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 5),(4, 6),(7, 10),(8, 11)]⟩]
theorem R005N024 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,true,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,true,false,false,false,false,false,false,false]] 9 [40,37,36,36,34,24,16,16,0] [1,0,1,1,1,0,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N024plans <;> decide +kernel
def R005N025plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 10),(6, 11),(7, 8)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 10),(6, 11),(7, 8)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 10),(6, 8),(7, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 10),(6, 8),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 10),(6, 7),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 10),(6, 7),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 8),(6, 10),(7, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 8),(6, 10),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 6),(7, 10),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 6),(7, 10),(8, 11)]⟩]
theorem R005N025 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,true,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,36,36,36,34,24,16,16,0] [0,1,1,1,1,0,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N025plans <;> decide +kernel
theorem R005N021 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,true,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false]] 10 [20,20,18,18,18,17,12,8,8,0] [1,1,1,1,1,1,0,1,1,0] [2,2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false,false,false],[false,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R005N022,R005N023,R005N024,R005N025,True.intro⟩
end EFLQuadHallTree
