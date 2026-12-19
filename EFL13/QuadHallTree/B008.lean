module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B007
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R001N067plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 10),(6, 11),(7, 8),(7, 9),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 10),(6, 11),(7, 8),(7, 9),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 10),(6, 7),(7, 8),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 10),(6, 7),(7, 8),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 7),(6, 10),(7, 8),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 7),(6, 10),(7, 8),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 7),(6, 8),(7, 10),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 7),(6, 8),(7, 10),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 7),(6, 8),(7, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 7),(6, 8),(7, 9),(8, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 7),(6, 8),(7, 8),(9, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 7),(6, 8),(7, 8),(9, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 7),(6, 7),(8, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 7),(6, 7),(8, 9),(8, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 6),(7, 8),(7, 10),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 6),(7, 8),(7, 10),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 6),(7, 8),(7, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 6),(7, 8),(7, 9),(8, 10),(9, 11)]⟩]
theorem R001N067 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,36,36,32,32,32,16,16,0] [0,1,1,2,2,2,1,1,0] [2,2,2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N067plans <;> decide +kernel
theorem R001N054 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false]] 10 [20,20,18,18,16,16,16,8,8,0] [1,1,1,1,2,2,2,1,1,0] [2,2,2,2,2,2,2,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false,false],[false,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R001N055,R001N056,R001N066,R001N067,True.intro⟩
theorem R001N053 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [11,10,10,9,9,8,8,8,4,4,0] [0,1,1,1,1,2,2,2,1,1,0] [2,2,2,2,2,2,2,2,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R001N054,True.intro⟩
def R001N071plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 10),(5, 11),(6, 7),(6, 8),(7, 9),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 10),(5, 11),(6, 7),(6, 8),(7, 9),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 10),(5, 6),(6, 11),(7, 8),(7, 9),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 10),(5, 6),(6, 11),(7, 8),(7, 9),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 10),(5, 6),(6, 7),(7, 8),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 10),(5, 6),(6, 7),(7, 8),(8, 9),(9, 11)]⟩]
theorem R001N071 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false]] 8 [72,64,64,64,64,33,32,0] [1,2,2,2,2,0,1,0] [2,2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N071plans <;> decide +kernel
def R001N072plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 10),(6, 11),(7, 8),(7, 9),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 10),(6, 11),(7, 8),(7, 9),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 10),(6, 7),(7, 8),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 10),(6, 7),(7, 8),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 7),(6, 10),(7, 8),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 7),(6, 10),(7, 8),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 7),(6, 8),(7, 10),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 7),(6, 8),(7, 10),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 7),(6, 8),(7, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 7),(6, 8),(7, 9),(8, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 7),(6, 8),(7, 8),(9, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 7),(6, 8),(7, 8),(9, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 7),(6, 7),(8, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 7),(6, 7),(8, 9),(8, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 6),(7, 8),(7, 10),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 6),(7, 8),(7, 10),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 6),(7, 8),(7, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 6),(7, 8),(7, 9),(8, 10),(9, 11)]⟩]
theorem R001N072 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[false,true,false,false,false,false,false,false]] 8 [72,65,64,64,64,32,32,0] [1,1,2,2,2,1,1,0] [2,2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N072plans <;> decide +kernel
def R001N073plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 5),(6, 10),(6, 11),(7, 8),(7, 9),(8, 9)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 5),(6, 10),(6, 11),(7, 8),(7, 9),(8, 9)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 5),(6, 7),(6, 10),(7, 8),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 5),(6, 7),(6, 10),(7, 8),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 5),(6, 7),(6, 8),(7, 10),(8, 9),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 5),(6, 7),(6, 8),(7, 10),(8, 9),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 5),(6, 7),(6, 8),(7, 9),(8, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 5),(6, 7),(6, 8),(7, 9),(8, 10),(9, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 5),(6, 7),(6, 8),(7, 8),(9, 10),(9, 11)],[],[(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 5),(6, 7),(6, 8),(7, 8),(9, 10),(9, 11)]⟩]
theorem R001N073 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] 8 [73,64,64,64,64,32,32,0] [0,2,2,2,2,1,1,0] [2,2,2,2,2,1,1,0] := by
  apply leaf _ _ _ _ _ R001N073plans <;> decide +kernel
theorem R001N070 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false]] 9 [40,36,32,32,32,32,16,16,0] [1,1,2,2,2,2,1,1,0] [2,2,2,2,2,2,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R001N071,R001N072,R001N073,True.intro⟩
theorem R001N069 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false]] 10 [22,20,18,16,16,16,16,8,8,0] [0,1,1,2,2,2,2,1,1,0] [2,2,2,2,2,2,2,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R001N070,True.intro⟩
end EFLQuadHallTree
