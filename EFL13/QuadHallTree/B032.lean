module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B031
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R005N091plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 4),(5, 10),(6, 7),(7, 8),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 4),(5, 10),(6, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 4),(5, 7),(6, 10),(7, 8),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 4),(5, 7),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 4),(5, 7),(6, 8),(7, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 4),(5, 7),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 4),(5, 7),(6, 7),(8, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 4),(5, 7),(6, 7),(8, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 4),(5, 6),(7, 8),(7, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 4),(5, 6),(7, 8),(7, 10),(8, 11)]⟩]
theorem R005N091 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,36,36,32,32,18,16,16,0] [0,1,1,2,2,0,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N091plans <;> decide +kernel
theorem R005N083 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false]] 10 [20,20,18,18,16,16,9,8,8,0] [1,1,1,1,2,2,0,1,1,0] [2,2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false,false],[false,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R005N084,R005N085,R005N090,R005N091,True.intro⟩
def R005N094plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 9),(4, 10),(5, 11),(6, 8),(7, 8)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 9),(4, 10),(5, 11),(6, 8),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 9),(4, 10),(5, 8),(6, 11),(7, 8)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 9),(4, 10),(5, 8),(6, 11),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 9),(4, 10),(5, 8),(6, 8),(7, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 9),(4, 10),(5, 8),(6, 8),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 9),(4, 10),(5, 8),(6, 7),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 9),(4, 10),(5, 8),(6, 7),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 9),(4, 10),(5, 7),(6, 8),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 9),(4, 10),(5, 7),(6, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 9),(4, 10),(5, 6),(7, 8),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 9),(4, 10),(5, 6),(7, 8),(8, 11)]⟩]
theorem R005N094 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,false,true,false,false]] 8 [72,72,68,64,34,33,32,0] [1,1,1,2,0,0,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N094plans <;> decide +kernel
def R005N095plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 9),(4, 8),(5, 10),(6, 11),(7, 8)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 9),(4, 8),(5, 10),(6, 11),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 9),(4, 8),(5, 10),(6, 8),(7, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 9),(4, 8),(5, 10),(6, 8),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 9),(4, 8),(5, 10),(6, 7),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 9),(4, 8),(5, 10),(6, 7),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 9),(4, 8),(5, 8),(6, 10),(7, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 9),(4, 8),(5, 8),(6, 10),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 9),(4, 8),(5, 7),(6, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 9),(4, 8),(5, 7),(6, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 9),(4, 8),(5, 6),(7, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 9),(4, 8),(5, 6),(7, 10),(8, 11)]⟩]
theorem R005N095 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false]] 8 [72,72,68,65,34,32,32,0] [1,1,1,1,0,1,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N095plans <;> decide +kernel
def R005N096plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 9),(4, 7),(5, 10),(6, 8),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 9),(4, 7),(5, 10),(6, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 9),(4, 7),(5, 8),(6, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 9),(4, 7),(5, 8),(6, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 9),(4, 7),(5, 6),(8, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 9),(4, 7),(5, 6),(8, 10),(8, 11)]⟩]
theorem R005N096 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[false,false,true,false,false,false,false,false]] 8 [72,72,69,64,34,32,32,0] [1,1,0,2,0,1,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N096plans <;> decide +kernel
def R005N097plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 9),(4, 5),(6, 10),(7, 8),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 9),(4, 5),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 9),(4, 5),(6, 8),(7, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 9),(4, 5),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 9),(4, 5),(6, 7),(8, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 9),(4, 5),(6, 7),(8, 10),(8, 11)]⟩]
theorem R005N097 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false],[true,false,false,false,false,false,false,false]] 8 [73,72,68,64,34,32,32,0] [0,1,1,2,0,1,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N097plans <;> decide +kernel
theorem R005N093 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false]] 9 [40,36,36,34,32,17,16,16,0] [1,1,1,1,2,0,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false],[false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R005N094,R005N095,R005N096,R005N097,True.intro⟩
def R005N098plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 8),(4, 9),(5, 10),(6, 11),(7, 8)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 8),(4, 9),(5, 10),(6, 11),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 8),(4, 9),(5, 10),(6, 8),(7, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 8),(4, 9),(5, 10),(6, 8),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 8),(4, 9),(5, 10),(6, 7),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 8),(4, 9),(5, 10),(6, 7),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 8),(4, 9),(5, 8),(6, 10),(7, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 8),(4, 9),(5, 8),(6, 10),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 8),(4, 9),(5, 7),(6, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 8),(4, 9),(5, 7),(6, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 8),(4, 9),(5, 6),(7, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 8),(4, 9),(5, 6),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 8),(4, 8),(5, 9),(6, 10),(7, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 8),(4, 8),(5, 9),(6, 10),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 8),(4, 7),(5, 9),(6, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 8),(4, 7),(5, 9),(6, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 7),(3, 8),(4, 5),(6, 9),(7, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 7),(3, 8),(4, 5),(6, 9),(7, 10),(8, 11)]⟩]
theorem R005N098 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false],[false,false,false,false,true,false,false,false,false]] 9 [40,36,36,34,33,16,16,16,0] [1,1,1,1,1,1,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N098plans <;> decide +kernel
end EFLQuadHallTree
