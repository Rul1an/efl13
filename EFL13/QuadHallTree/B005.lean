module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B004
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R001N043plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 4),(6, 10),(7, 8),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 4),(6, 10),(7, 8),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 4),(6, 8),(7, 10),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 4),(6, 8),(7, 10),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 4),(6, 8),(7, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 4),(6, 8),(7, 9),(8, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 4),(6, 8),(7, 8),(9, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 4),(6, 8),(7, 8),(9, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 4),(6, 7),(8, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 5),(3, 4),(6, 7),(8, 9),(8, 10),(9, 11)]⟩]
theorem R001N043 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,38,36,36,32,32,16,16,0] [0,0,1,1,2,2,1,1,0] [2,2,2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N043plans <;> decide +kernel
theorem R001N035 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false,false]] 10 [20,20,19,18,18,16,16,8,8,0] [1,1,0,1,1,2,2,1,1,0] [2,2,2,2,2,2,2,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false,false,false],[false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R001N036,R001N037,R001N042,R001N043,True.intro⟩
def R001N046plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 10),(5, 11),(6, 8),(7, 9),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 10),(5, 11),(6, 8),(7, 9),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 10),(5, 8),(6, 11),(7, 9),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 10),(5, 8),(6, 11),(7, 9),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 10),(5, 8),(6, 9),(7, 11),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 10),(5, 8),(6, 9),(7, 11),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 10),(5, 8),(6, 9),(7, 9),(8, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 10),(5, 8),(6, 9),(7, 9),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 10),(5, 8),(6, 9),(7, 8),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 10),(5, 8),(6, 9),(7, 8),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 10),(5, 8),(6, 8),(7, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 10),(5, 8),(6, 8),(7, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 10),(5, 8),(6, 7),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 10),(5, 8),(6, 7),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 10),(5, 6),(7, 8),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 10),(5, 6),(7, 8),(8, 9),(9, 11)]⟩]
theorem R001N046 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false]] 8 [72,72,72,64,64,33,32,0] [1,1,1,2,2,0,1,0] [2,2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N046plans <;> decide +kernel
def R001N048plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 10),(6, 11),(7, 9),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 10),(6, 11),(7, 9),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 10),(6, 9),(7, 11),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 10),(6, 9),(7, 11),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 10),(6, 9),(7, 9),(8, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 10),(6, 9),(7, 9),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 10),(6, 9),(7, 8),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 10),(6, 9),(7, 8),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 10),(6, 8),(7, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 10),(6, 8),(7, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 10),(6, 7),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 10),(6, 7),(8, 9),(9, 11)]⟩]
theorem R001N048 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false],[false,false,false,false,true,false,false]] 7 [144,144,130,128,65,64,0] [1,1,1,2,0,1,0] [2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N048plans <;> decide +kernel
def R001N049plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 9),(6, 10),(7, 11),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 9),(6, 10),(7, 11),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 9),(6, 10),(7, 9),(8, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 9),(6, 10),(7, 9),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 9),(6, 10),(7, 8),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 9),(6, 10),(7, 8),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 9),(6, 9),(7, 10),(8, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 9),(6, 9),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 9),(6, 8),(7, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 9),(6, 8),(7, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 9),(6, 7),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 9),(6, 7),(8, 10),(9, 11)]⟩]
theorem R001N049 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false],[false,false,false,true,false,false,false]] 7 [144,144,130,129,64,64,0] [1,1,1,1,1,1,0] [2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N049plans <;> decide +kernel
def R001N050plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 8),(6, 10),(7, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 8),(6, 10),(7, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 8),(6, 9),(7, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 8),(6, 9),(7, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 8),(6, 7),(9, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 8),(6, 7),(9, 10),(9, 11)]⟩]
theorem R001N050 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false],[false,false,true,false,false,false,false]] 7 [144,144,131,128,64,64,0] [1,1,0,2,1,1,0] [2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N050plans <;> decide +kernel
def R001N051plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 6),(7, 10),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 6),(7, 10),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 6),(7, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 6),(7, 9),(8, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 6),(7, 8),(9, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 3),(4, 8),(5, 6),(7, 8),(9, 10),(9, 11)]⟩]
theorem R001N051 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false]] 7 [145,144,130,128,64,64,0] [0,1,1,2,1,1,0] [2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N051plans <;> decide +kernel
theorem R001N047 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false]] 8 [72,72,72,65,64,32,32,0] [1,1,1,1,2,1,1,0] [2,2,2,2,2,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,true,false,false],[false,false,false,true,false,false,false],[false,false,true,false,false,false,false],[true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R001N048,R001N049,R001N050,R001N051,True.intro⟩
end EFLQuadHallTree
