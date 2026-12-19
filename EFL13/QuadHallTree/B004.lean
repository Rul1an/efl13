module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B003
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R001N012 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false]] 10 [20,20,18,18,18,17,16,8,8,0] [1,1,1,1,1,1,2,1,1,0] [2,2,2,2,2,2,2,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false],[false,false,false,false,false,true,false,false,false],[false,false,false,false,true,false,false,false,false],[false,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R001N013,R001N018,R001N023,R001N024,R001N029,True.intro⟩
def R001N036plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 10),(4, 11),(6, 8),(7, 9),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 10),(4, 11),(6, 8),(7, 9),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 10),(4, 8),(6, 11),(7, 9),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 10),(4, 8),(6, 11),(7, 9),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 10),(4, 8),(6, 9),(7, 11),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 10),(4, 8),(6, 9),(7, 11),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 10),(4, 8),(6, 9),(7, 9),(8, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 10),(4, 8),(6, 9),(7, 9),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 10),(4, 8),(6, 9),(7, 8),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 10),(4, 8),(6, 9),(7, 8),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 10),(4, 8),(6, 8),(7, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 10),(4, 8),(6, 8),(7, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 10),(4, 8),(6, 7),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 10),(4, 8),(6, 7),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 10),(4, 6),(7, 8),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 10),(4, 6),(7, 8),(8, 9),(9, 11)]⟩]
theorem R001N036 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false]] 9 [40,38,36,36,32,32,17,16,0] [1,0,1,1,2,2,0,1,0] [2,2,2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N036plans <;> decide +kernel
def R001N038plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 10),(6, 11),(7, 9),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 10),(6, 11),(7, 9),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 10),(6, 9),(7, 11),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 10),(6, 9),(7, 11),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 10),(6, 9),(7, 9),(8, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 10),(6, 9),(7, 9),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 10),(6, 9),(7, 8),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 10),(6, 9),(7, 8),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 10),(6, 8),(7, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 10),(6, 8),(7, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 10),(6, 7),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 10),(6, 7),(8, 9),(9, 11)]⟩]
theorem R001N038 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false]] 8 [76,72,72,66,64,33,32,0] [0,1,1,1,2,0,1,0] [2,2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N038plans <;> decide +kernel
def R001N039plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 9),(6, 10),(7, 11),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 9),(6, 10),(7, 11),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 9),(6, 10),(7, 9),(8, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 9),(6, 10),(7, 9),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 9),(6, 10),(7, 8),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 9),(6, 10),(7, 8),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 9),(6, 9),(7, 10),(8, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 9),(6, 9),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 9),(6, 8),(7, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 9),(6, 8),(7, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 9),(6, 7),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 9),(6, 7),(8, 10),(9, 11)]⟩]
theorem R001N039 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false],[false,false,false,false,true,false,false,false]] 8 [76,72,72,66,65,32,32,0] [0,1,1,1,1,1,1,0] [2,2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N039plans <;> decide +kernel
def R001N040plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 8),(6, 10),(7, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 8),(6, 10),(7, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 8),(6, 9),(7, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 8),(6, 9),(7, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 8),(6, 7),(9, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 8),(6, 7),(9, 10),(9, 11)]⟩]
theorem R001N040 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false],[false,false,false,true,false,false,false,false]] 8 [76,72,72,67,64,32,32,0] [0,1,1,0,2,1,1,0] [2,2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N040plans <;> decide +kernel
def R001N041plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 6),(7, 10),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 6),(7, 10),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 6),(7, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 6),(7, 9),(8, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 6),(7, 8),(9, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 8),(4, 6),(7, 8),(9, 10),(9, 11)]⟩]
theorem R001N041 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false],[false,true,false,false,false,false,false,false]] 8 [76,73,72,66,64,32,32,0] [0,0,1,1,2,1,1,0] [2,2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N041plans <;> decide +kernel
theorem R001N037 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false]] 9 [40,38,36,36,33,32,16,16,0] [1,0,1,1,1,2,1,1,0] [2,2,2,2,2,2,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false],[false,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R001N038,R001N039,R001N040,R001N041,True.intro⟩
def R001N042plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 6),(4, 10),(7, 8),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 6),(4, 10),(7, 8),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 6),(4, 8),(7, 10),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 6),(4, 8),(7, 10),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 6),(4, 8),(7, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 6),(4, 8),(7, 9),(8, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 6),(4, 8),(7, 8),(9, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 6),(4, 8),(7, 8),(9, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 6),(4, 7),(8, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 6),(4, 7),(8, 9),(8, 10),(9, 11)]⟩]
theorem R001N042 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false,false],[false,false,true,false,false,false,false,false,false]] 9 [40,38,37,36,32,32,16,16,0] [1,0,0,1,2,2,1,1,0] [2,2,2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N042plans <;> decide +kernel
end EFLQuadHallTree
