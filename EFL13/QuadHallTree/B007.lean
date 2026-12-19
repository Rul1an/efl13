module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B006
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R001N061plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 8),(5, 8),(6, 10),(7, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 8),(5, 8),(6, 10),(7, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 8),(5, 8),(6, 9),(7, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 8),(5, 8),(6, 9),(7, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 8),(5, 8),(6, 7),(9, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 8),(5, 8),(6, 7),(9, 10),(9, 11)]⟩]
theorem R001N061 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,false,true,false,false,false,false],[false,false,true,false,false,false,false]] 7 [144,132,131,128,64,64,0] [1,1,0,2,1,1,0] [2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N061plans <;> decide +kernel
def R001N062plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 8),(5, 7),(6, 10),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 8),(5, 7),(6, 10),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 8),(5, 7),(6, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 8),(5, 7),(6, 9),(8, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 8),(5, 7),(6, 8),(9, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 8),(5, 7),(6, 8),(9, 10),(9, 11)]⟩]
theorem R001N062 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,false,true,false,false,false,false],[false,true,false,false,false,false,false]] 7 [144,133,130,128,64,64,0] [1,0,1,2,1,1,0] [2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N062plans <;> decide +kernel
def R001N063plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 8),(5, 6),(7, 10),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 8),(5, 6),(7, 10),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 8),(5, 6),(7, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 8),(5, 6),(7, 9),(8, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 8),(5, 6),(7, 8),(9, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 8),(5, 6),(7, 8),(9, 10),(9, 11)]⟩]
theorem R001N063 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false]] 7 [145,132,130,128,64,64,0] [0,1,1,2,1,1,0] [2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N063plans <;> decide +kernel
theorem R001N058 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,false,true,false,false,false,false]] 8 [72,72,66,65,64,32,32,0] [1,1,1,1,2,1,1,0] [2,2,2,2,2,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,true,false,false],[false,false,false,true,false,false,false],[false,false,true,false,false,false,false],[false,true,false,false,false,false,false],[true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R001N059,R001N060,R001N061,R001N062,R001N063,True.intro⟩
def R001N064plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 7),(5, 10),(6, 8),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 7),(5, 10),(6, 8),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 7),(5, 8),(6, 10),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 7),(5, 8),(6, 10),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 7),(5, 8),(6, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 7),(5, 8),(6, 9),(8, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 7),(5, 8),(6, 8),(9, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 7),(5, 8),(6, 8),(9, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 7),(5, 6),(8, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 7),(5, 6),(8, 9),(8, 10),(9, 11)]⟩]
theorem R001N064 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,true,false,false,false,false,false]] 8 [72,72,67,64,64,32,32,0] [1,1,0,2,2,1,1,0] [2,2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N064plans <;> decide +kernel
def R001N065plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 5),(6, 10),(7, 8),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 5),(6, 10),(7, 8),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 5),(6, 8),(7, 10),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 5),(6, 8),(7, 10),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 5),(6, 8),(7, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 5),(6, 8),(7, 9),(8, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 5),(6, 8),(7, 8),(9, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 5),(6, 8),(7, 8),(9, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 5),(6, 7),(8, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 5),(6, 7),(8, 9),(8, 10),(9, 11)]⟩]
theorem R001N065 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [73,72,66,64,64,32,32,0] [0,1,1,2,2,1,1,0] [2,2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N065plans <;> decide +kernel
theorem R001N056 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false]] 9 [40,36,36,33,32,32,16,16,0] [1,1,1,1,2,2,1,1,0] [2,2,2,2,2,2,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false],[false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R001N057,R001N058,R001N064,R001N065,True.intro⟩
def R001N066plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 10),(6, 11),(7, 8),(7, 9),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 10),(6, 11),(7, 8),(7, 9),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 10),(6, 7),(7, 8),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 10),(6, 7),(7, 8),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 7),(6, 10),(7, 8),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 7),(6, 10),(7, 8),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 7),(6, 8),(7, 10),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 7),(6, 8),(7, 10),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 7),(6, 8),(7, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 7),(6, 8),(7, 9),(8, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 7),(6, 8),(7, 8),(9, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 7),(6, 8),(7, 8),(9, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 7),(6, 7),(8, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 7),(6, 7),(8, 9),(8, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 6),(7, 8),(7, 10),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 6),(7, 8),(7, 10),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 6),(7, 8),(7, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 6),(7, 8),(7, 9),(8, 10),(9, 11)]⟩]
theorem R001N066 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,true,false,false,false,false,false,false,false]] 9 [40,37,36,32,32,32,16,16,0] [1,0,1,2,2,2,1,1,0] [2,2,2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N066plans <;> decide +kernel
end EFLQuadHallTree
