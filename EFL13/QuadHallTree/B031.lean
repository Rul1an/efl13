module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B030
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R005N060 : EFLQuadHall.Node [[true,true,true,false,false,false,false,false,true,false,false,false]] 12 [7,5,5,4,4,4,4,4,3,2,2,0] [2,1,1,2,2,2,2,2,0,1,1,0] [3,2,2,2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,true,true,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R005N061,R005N075,R005N080,True.intro⟩
def R005N084plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 10),(4, 11),(5, 7),(6, 8),(7, 8)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 10),(4, 11),(5, 7),(6, 8),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 10),(4, 7),(5, 11),(6, 8),(7, 8)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 10),(4, 7),(5, 11),(6, 8),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 10),(4, 7),(5, 8),(6, 11),(7, 8)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 10),(4, 7),(5, 8),(6, 11),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 10),(4, 7),(5, 8),(6, 8),(7, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 10),(4, 7),(5, 8),(6, 8),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 10),(4, 7),(5, 8),(6, 7),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 10),(4, 7),(5, 8),(6, 7),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 10),(4, 7),(5, 7),(6, 8),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 10),(4, 7),(5, 7),(6, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 10),(4, 7),(5, 6),(7, 8),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 10),(4, 7),(5, 6),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 10),(4, 5),(6, 7),(7, 8),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 10),(4, 5),(6, 7),(7, 8),(8, 11)]⟩]
theorem R005N084 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[false,false,false,false,false,false,true,false,false]] 9 [40,36,36,32,32,18,17,16,0] [1,1,1,2,2,0,0,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N084plans <;> decide +kernel
def R005N086plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 7),(4, 10),(5, 11),(6, 8),(7, 8)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 7),(4, 10),(5, 11),(6, 8),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 7),(4, 10),(5, 8),(6, 11),(7, 8)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 7),(4, 10),(5, 8),(6, 11),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 7),(4, 10),(5, 8),(6, 8),(7, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 7),(4, 10),(5, 8),(6, 8),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 7),(4, 10),(5, 8),(6, 7),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 7),(4, 10),(5, 8),(6, 7),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 7),(4, 10),(5, 7),(6, 8),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 7),(4, 10),(5, 7),(6, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 7),(4, 10),(5, 6),(7, 8),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 7),(4, 10),(5, 6),(7, 8),(8, 11)]⟩]
theorem R005N086 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false]] 8 [72,72,66,64,36,33,32,0] [1,1,1,2,0,0,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N086plans <;> decide +kernel
def R005N087plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 7),(4, 8),(5, 10),(6, 11),(7, 8)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 7),(4, 8),(5, 10),(6, 11),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 7),(4, 8),(5, 10),(6, 8),(7, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 7),(4, 8),(5, 10),(6, 8),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 7),(4, 8),(5, 10),(6, 7),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 7),(4, 8),(5, 10),(6, 7),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 7),(4, 8),(5, 8),(6, 10),(7, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 7),(4, 8),(5, 8),(6, 10),(7, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 7),(4, 8),(5, 7),(6, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 7),(4, 8),(5, 7),(6, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 7),(4, 8),(5, 6),(7, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 7),(4, 8),(5, 6),(7, 10),(8, 11)]⟩]
theorem R005N087 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,false,true,false,false,false,false]] 8 [72,72,66,65,36,32,32,0] [1,1,1,1,0,1,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N087plans <;> decide +kernel
def R005N088plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 7),(4, 7),(5, 10),(6, 8),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 7),(4, 7),(5, 10),(6, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 7),(4, 7),(5, 8),(6, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 7),(4, 7),(5, 8),(6, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 7),(4, 7),(5, 6),(8, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 7),(4, 7),(5, 6),(8, 10),(8, 11)]⟩]
theorem R005N088 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,true,false,false,false,false,false]] 8 [72,72,67,64,36,32,32,0] [1,1,0,2,0,1,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N088plans <;> decide +kernel
def R005N089plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 7),(4, 5),(6, 10),(7, 8),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 7),(4, 5),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 7),(4, 5),(6, 8),(7, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 7),(4, 5),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 7),(4, 5),(6, 7),(8, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 7),(4, 5),(6, 7),(8, 10),(8, 11)]⟩]
theorem R005N089 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [73,72,66,64,36,32,32,0] [0,1,1,2,0,1,1,0] [2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N089plans <;> decide +kernel
theorem R005N085 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false]] 9 [40,36,36,33,32,18,16,16,0] [1,1,1,1,2,0,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false],[false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R005N086,R005N087,R005N088,R005N089,True.intro⟩
def R005N090plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 5),(4, 10),(6, 7),(7, 8),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 5),(4, 10),(6, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 5),(4, 7),(6, 10),(7, 8),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 5),(4, 7),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 5),(4, 7),(6, 8),(7, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 5),(4, 7),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 5),(4, 7),(6, 7),(8, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 5),(4, 7),(6, 7),(8, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 9),(3, 5),(4, 6),(7, 8),(7, 10),(8, 11)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 9),(3, 5),(4, 6),(7, 8),(7, 10),(8, 11)]⟩]
theorem R005N090 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false],[false,true,false,false,false,false,false,false,false]] 9 [40,37,36,32,32,18,16,16,0] [1,0,1,2,2,0,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N090plans <;> decide +kernel
end EFLQuadHallTree
