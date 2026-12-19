module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B041
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R006N059plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 5),(2, 7),(3, 6),(4, 9),(7, 8),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 5),(2, 7),(3, 6),(4, 9),(7, 8),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 5),(2, 7),(3, 6),(4, 8),(7, 9),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 5),(2, 7),(3, 6),(4, 8),(7, 9),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 5),(2, 7),(3, 6),(4, 7),(8, 9),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 5),(2, 7),(3, 6),(4, 7),(8, 9),(8, 10)]⟩]
theorem R006N059 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false]] 9 [40,38,37,34,32,16,16,0,0] [1,0,0,1,2,1,1,0,0] [2,2,2,2,2,1,1,0,0] := by
  apply leaf _ _ _ _ _ R006N059plans <;> decide +kernel
def R006N060plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 5),(2, 7),(3, 4),(6, 9),(7, 8),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 5),(2, 7),(3, 4),(6, 9),(7, 8),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 5),(2, 7),(3, 4),(6, 8),(7, 9),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 5),(2, 7),(3, 4),(6, 8),(7, 9),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 5),(2, 7),(3, 4),(6, 7),(8, 9),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 5),(2, 7),(3, 4),(6, 7),(8, 9),(8, 10)]⟩]
theorem R006N060 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,38,36,34,32,16,16,0,0] [0,0,1,1,2,1,1,0,0] [2,2,2,2,2,1,1,0,0] := by
  apply leaf _ _ _ _ _ R006N060plans <;> decide +kernel
theorem R006N055 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false]] 10 [20,20,19,18,17,16,8,8,0,0] [1,1,0,1,1,2,1,1,0,0] [2,2,2,2,2,2,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,false,false,false],[false,false,false,false,true,false,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R006N056,R006N057,R006N058,R006N059,R006N060,True.intro⟩
def R006N061plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 5),(2, 6),(3, 9),(4, 7),(7, 8),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 5),(2, 6),(3, 9),(4, 7),(7, 8),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 5),(2, 6),(3, 7),(4, 9),(7, 8),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 5),(2, 6),(3, 7),(4, 9),(7, 8),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 5),(2, 6),(3, 7),(4, 8),(7, 9),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 5),(2, 6),(3, 7),(4, 8),(7, 9),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 5),(2, 6),(3, 7),(4, 7),(8, 9),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 5),(2, 6),(3, 7),(4, 7),(8, 9),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 5),(2, 6),(3, 4),(7, 8),(7, 9),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 5),(2, 6),(3, 4),(7, 8),(7, 9),(8, 10)]⟩]
theorem R006N061 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [20,20,19,19,16,16,8,8,0,0] [1,1,0,0,2,2,1,1,0,0] [2,2,2,2,2,2,1,1,0,0] := by
  apply leaf _ _ _ _ _ R006N061plans <;> decide +kernel
def R006N064plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 3),(2, 7),(4, 9),(5, 10),(6, 8),(7, 8)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 9),(5, 10),(6, 8),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 3),(2, 7),(4, 9),(5, 8),(6, 10),(7, 8)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 9),(5, 8),(6, 10),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 3),(2, 7),(4, 9),(5, 8),(6, 8),(7, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 9),(5, 8),(6, 8),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 3),(2, 7),(4, 9),(5, 8),(6, 7),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 9),(5, 8),(6, 7),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 3),(2, 7),(4, 9),(5, 7),(6, 8),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 9),(5, 7),(6, 8),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 3),(2, 7),(4, 9),(5, 6),(7, 8),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 9),(5, 6),(7, 8),(8, 10)]⟩]
theorem R006N064 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false]] 8 [72,72,68,64,33,32,0,0] [1,1,1,2,0,1,0,0] [2,2,2,2,1,1,0,0] := by
  apply leaf _ _ _ _ _ R006N064plans <;> decide +kernel
def R006N065plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 3),(2, 7),(4, 8),(5, 9),(6, 10),(7, 8)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 8),(5, 9),(6, 10),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 3),(2, 7),(4, 8),(5, 9),(6, 8),(7, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 8),(5, 9),(6, 8),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 3),(2, 7),(4, 8),(5, 9),(6, 7),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 8),(5, 9),(6, 7),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 3),(2, 7),(4, 8),(5, 8),(6, 9),(7, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 8),(5, 8),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 3),(2, 7),(4, 8),(5, 7),(6, 9),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 8),(5, 7),(6, 9),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 3),(2, 7),(4, 8),(5, 6),(7, 9),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 8),(5, 6),(7, 9),(8, 10)]⟩]
theorem R006N065 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false]] 8 [72,72,68,65,32,32,0,0] [1,1,1,1,1,1,0,0] [2,2,2,2,1,1,0,0] := by
  apply leaf _ _ _ _ _ R006N065plans <;> decide +kernel
def R006N066plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 3),(2, 7),(4, 7),(5, 9),(6, 8),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 7),(5, 9),(6, 8),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 3),(2, 7),(4, 7),(5, 8),(6, 9),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 7),(5, 8),(6, 9),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 3),(2, 7),(4, 7),(5, 6),(8, 9),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 7),(5, 6),(8, 9),(8, 10)]⟩]
theorem R006N066 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,true,false,false,false,false,false]] 8 [72,72,69,64,32,32,0,0] [1,1,0,2,1,1,0,0] [2,2,2,2,1,1,0,0] := by
  apply leaf _ _ _ _ _ R006N066plans <;> decide +kernel
def R006N067plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 3),(2, 7),(4, 5),(6, 9),(7, 8),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 5),(6, 9),(7, 8),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 3),(2, 7),(4, 5),(6, 8),(7, 9),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 5),(6, 8),(7, 9),(8, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(2, 3),(2, 7),(4, 5),(6, 7),(8, 9),(8, 10)],[],[(1, 5),(0, 1),(0, 2),(0, 3),(0, 4),(1, 6),(2, 3),(2, 7),(4, 5),(6, 7),(8, 9),(8, 10)]⟩]
theorem R006N067 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [73,72,68,64,32,32,0,0] [0,1,1,2,1,1,0,0] [2,2,2,2,1,1,0,0] := by
  apply leaf _ _ _ _ _ R006N067plans <;> decide +kernel
end EFLQuadHallTree
