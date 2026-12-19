module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B024
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R005N031 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,true,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,true,false,false,false,false,false]] 9 [40,36,36,33,32,24,16,16,0] [1,1,1,1,2,0,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false],[false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R005N032,R005N033,R005N034,R005N035,True.intro⟩
def R005N036plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 5),(1, 6),(3, 5),(4, 10),(6, 7),(7, 8),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 10),(6, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 5),(1, 6),(3, 5),(4, 7),(6, 10),(7, 8),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 7),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 5),(1, 6),(3, 5),(4, 7),(6, 8),(7, 10),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 7),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 5),(1, 6),(3, 5),(4, 7),(6, 7),(8, 10),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 7),(6, 7),(8, 10),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 5),(1, 6),(3, 5),(4, 6),(7, 8),(7, 10),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 6),(7, 8),(7, 10),(8, 11)]⟩]
theorem R005N036 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,true,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,true,false,false,false,false,false,false,false]] 9 [40,37,36,32,32,24,16,16,0] [1,0,1,2,2,0,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N036plans <;> decide +kernel
def R005N037plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 5),(1, 6),(3, 4),(5, 10),(6, 7),(7, 8),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 10),(6, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 5),(1, 6),(3, 4),(5, 7),(6, 10),(7, 8),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 7),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 5),(1, 6),(3, 4),(5, 7),(6, 8),(7, 10),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 7),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 5),(1, 6),(3, 4),(5, 7),(6, 7),(8, 10),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 7),(6, 7),(8, 10),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 5),(1, 6),(3, 4),(5, 6),(7, 8),(7, 10),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 6),(7, 8),(7, 10),(8, 11)]⟩]
theorem R005N037 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,true,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,36,36,32,32,24,16,16,0] [0,1,1,2,2,0,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N037plans <;> decide +kernel
theorem R005N029 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,true,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false]] 10 [20,20,18,18,16,16,12,8,8,0] [1,1,1,1,2,2,0,1,1,0] [2,2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false,false],[false,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R005N030,R005N031,R005N036,R005N037,True.intro⟩
theorem R005N028 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,true,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [11,10,10,9,9,8,8,6,4,4,0] [0,1,1,1,1,2,2,0,1,1,0] [2,2,2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R005N029,True.intro⟩
def R005N038plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 3),(1, 5),(4, 10),(5, 11),(6, 7),(6, 8),(7, 8)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 10),(5, 11),(6, 7),(6, 8),(7, 8)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 3),(1, 5),(4, 10),(5, 6),(6, 7),(7, 8),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 10),(5, 6),(6, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 3),(1, 5),(4, 6),(5, 10),(6, 7),(7, 8),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 10),(6, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 3),(1, 5),(4, 6),(5, 7),(6, 10),(7, 8),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 7),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 3),(1, 5),(4, 6),(5, 7),(6, 8),(7, 10),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 7),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 3),(1, 5),(4, 6),(5, 7),(6, 7),(8, 10),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 7),(6, 7),(8, 10),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 3),(1, 5),(4, 6),(5, 6),(7, 8),(7, 10),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 6),(5, 6),(7, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 3),(1, 5),(4, 5),(6, 7),(6, 10),(7, 8),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 5),(6, 7),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 3),(1, 5),(4, 5),(6, 7),(6, 8),(7, 10),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 5),(4, 5),(6, 7),(6, 8),(7, 10),(8, 11)]⟩]
theorem R005N038 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,true,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [11,11,10,9,8,8,8,6,4,4,0] [0,0,1,1,2,2,2,0,1,1,0] [2,2,2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N038plans <;> decide +kernel
def R005N039plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 3),(1, 4),(5, 10),(5, 11),(6, 7),(6, 8),(7, 8)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(5, 10),(5, 11),(6, 7),(6, 8),(7, 8)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 3),(1, 4),(5, 6),(5, 10),(6, 7),(7, 8),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(5, 6),(5, 10),(6, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 3),(1, 4),(5, 6),(5, 7),(6, 10),(7, 8),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(5, 6),(5, 7),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 3),(1, 4),(5, 6),(5, 7),(6, 8),(7, 10),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(5, 6),(5, 7),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 9),(1, 2),(1, 3),(1, 4),(5, 6),(5, 7),(6, 7),(8, 10),(8, 11)],[],[(0, 9),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(5, 6),(5, 7),(6, 7),(8, 10),(8, 11)]⟩]
theorem R005N039 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,true,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [11,11,11,8,8,8,8,6,4,4,0] [0,0,0,2,2,2,2,0,1,1,0] [2,2,2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R005N039plans <;> decide +kernel
theorem R005N014 : EFLQuadHall.Node [[false,true,true,true,false,false,false,false,true,false,false,false]] 12 [6,5,5,5,4,4,4,4,3,2,2,0] [3,1,1,1,2,2,2,2,0,1,1,0] [3,2,2,2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R005N015,R005N028,R005N038,R005N039,True.intro⟩
end EFLQuadHallTree
