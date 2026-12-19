module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B002
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R001N028plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 5),(4, 6),(7, 10),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 5),(4, 6),(7, 10),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 5),(4, 6),(7, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 5),(4, 6),(7, 9),(8, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 5),(4, 6),(7, 8),(9, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 5),(4, 6),(7, 8),(9, 10),(9, 11)]⟩]
theorem R001N028 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,true,false,false,false,false,false,false,false],[false,true,false,false,false,false,false,false]] 8 [74,73,72,68,64,32,32,0] [0,0,1,1,2,1,1,0] [2,2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N028plans <;> decide +kernel
theorem R001N024 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[false,true,false,false,false,false,false,false,false]] 9 [40,37,36,36,34,32,16,16,0] [1,0,1,1,1,2,1,1,0] [2,2,2,2,2,2,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false],[false,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R001N025,R001N026,R001N027,R001N028,True.intro⟩
def R001N031plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 10),(6, 11),(7, 9),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 10),(6, 11),(7, 9),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 10),(6, 9),(7, 11),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 10),(6, 9),(7, 11),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 10),(6, 9),(7, 9),(8, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 10),(6, 9),(7, 9),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 10),(6, 9),(7, 8),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 10),(6, 9),(7, 8),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 10),(6, 8),(7, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 10),(6, 8),(7, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 10),(6, 7),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 10),(6, 7),(8, 9),(9, 11)]⟩]
theorem R001N031 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false],[false,false,false,false,true,false,false]] 7 [144,144,136,128,65,64,0] [1,1,1,2,0,1,0] [2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N031plans <;> decide +kernel
def R001N032plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 9),(6, 10),(7, 11),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 9),(6, 10),(7, 11),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 9),(6, 10),(7, 9),(8, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 9),(6, 10),(7, 9),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 9),(6, 10),(7, 8),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 9),(6, 10),(7, 8),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 9),(6, 9),(7, 10),(8, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 9),(6, 9),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 9),(6, 8),(7, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 9),(6, 8),(7, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 9),(6, 7),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 9),(6, 7),(8, 10),(9, 11)]⟩]
theorem R001N032 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false]] 7 [144,144,136,129,64,64,0] [1,1,1,1,1,1,0] [2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N032plans <;> decide +kernel
def R001N033plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 8),(6, 10),(7, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 8),(6, 10),(7, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 8),(6, 9),(7, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 8),(6, 9),(7, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 8),(6, 7),(9, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 8),(6, 7),(9, 10),(9, 11)]⟩]
theorem R001N033 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false],[false,false,true,false,false,false,false]] 7 [144,144,137,128,64,64,0] [1,1,0,2,1,1,0] [2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N033plans <;> decide +kernel
def R001N034plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 6),(7, 10),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 6),(7, 10),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 6),(7, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 6),(7, 9),(8, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 6),(7, 8),(9, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 5),(1, 6),(1, 7),(2, 8),(3, 4),(5, 6),(7, 8),(9, 10),(9, 11)]⟩]
theorem R001N034 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false]] 7 [145,144,136,128,64,64,0] [0,1,1,2,1,1,0] [2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N034plans <;> decide +kernel
theorem R001N030 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false]] 8 [72,72,72,68,64,32,32,0] [1,1,1,1,2,1,1,0] [2,2,2,2,2,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,true,false,false],[false,false,false,true,false,false,false],[false,false,true,false,false,false,false],[true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R001N031,R001N032,R001N033,R001N034,True.intro⟩
theorem R001N029 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,36,36,36,34,32,16,16,0] [0,1,1,1,1,2,1,1,0] [2,2,2,2,2,2,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R001N030,True.intro⟩
end EFLQuadHallTree
