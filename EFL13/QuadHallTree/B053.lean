module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B052
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R009N051plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 8),(1, 9),(3, 6),(4, 10),(5, 7),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 9),(3, 6),(4, 10),(5, 7),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 8),(1, 9),(3, 6),(4, 7),(5, 10),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 9),(3, 6),(4, 7),(5, 10),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 8),(1, 9),(3, 6),(4, 5),(7, 10),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 9),(3, 6),(4, 5),(7, 10),(7, 11)]⟩]
theorem R009N051 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,true,false,false,false,false,false,false]] 9 [40,40,37,32,20,20,16,16,0] [1,1,0,2,0,0,1,1,0] [2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R009N051plans <;> decide +kernel
def R009N052plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 8),(1, 9),(3, 4),(5, 10),(6, 7),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 9),(3, 4),(5, 10),(6, 7),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 8),(1, 9),(3, 4),(5, 7),(6, 10),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 9),(3, 4),(5, 7),(6, 10),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 8),(1, 9),(3, 4),(5, 6),(7, 10),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 9),(3, 4),(5, 6),(7, 10),(7, 11)]⟩]
theorem R009N052 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,36,32,20,20,16,16,0] [0,1,1,2,0,0,1,1,0] [2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R009N052plans <;> decide +kernel
theorem R009N048 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false,false]] 10 [20,20,20,18,16,10,10,8,8,0] [1,1,1,1,2,0,0,1,1,0] [2,2,2,2,2,1,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R009N049,R009N050,R009N051,R009N052,True.intro⟩
theorem R009N047 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,false,true,true,false,false,false]] 11 [11,10,10,10,9,8,5,5,4,4,0] [0,1,1,1,1,2,0,0,1,1,0] [2,2,2,2,2,2,1,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R009N048,True.intro⟩
def R009N053plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(1, 8),(3, 9),(4, 10),(5, 11),(6, 7)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(3, 9),(4, 10),(5, 11),(6, 7)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(1, 8),(3, 9),(4, 10),(5, 6),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(3, 9),(4, 10),(5, 6),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(1, 8),(3, 9),(4, 6),(5, 10),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(3, 9),(4, 6),(5, 10),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(1, 8),(3, 9),(4, 5),(6, 10),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(3, 9),(4, 5),(6, 10),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(1, 8),(3, 6),(4, 9),(5, 10),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(3, 6),(4, 9),(5, 10),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(1, 8),(3, 4),(5, 9),(6, 10),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(3, 4),(5, 9),(6, 10),(7, 11)]⟩]
theorem R009N053 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false]] 11 [11,10,10,10,9,9,5,4,4,4,0] [0,1,1,1,1,1,0,1,1,1,0] [2,2,2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R009N053plans <;> decide +kernel
def R009N054plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 8),(1, 9),(4, 10),(5, 6),(6, 7),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 9),(4, 10),(5, 6),(6, 7),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 8),(1, 9),(4, 6),(5, 10),(6, 7),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 9),(4, 6),(5, 10),(6, 7),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 8),(1, 9),(4, 6),(5, 7),(6, 10),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 9),(4, 6),(5, 7),(6, 10),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 8),(1, 9),(4, 6),(5, 6),(7, 10),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 9),(4, 6),(5, 6),(7, 10),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 8),(1, 9),(4, 5),(6, 7),(6, 10),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 9),(4, 5),(6, 7),(6, 10),(7, 11)]⟩]
theorem R009N054 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false]] 11 [11,11,10,10,8,8,5,5,4,4,0] [0,0,1,1,2,2,0,0,1,1,0] [2,2,2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R009N054plans <;> decide +kernel
def R009N055plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 8),(4, 9),(5, 10),(6, 7),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(4, 9),(5, 10),(6, 7),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 8),(4, 9),(5, 7),(6, 10),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(4, 9),(5, 7),(6, 10),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 8),(4, 9),(5, 6),(7, 10),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(4, 9),(5, 6),(7, 10),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 8),(4, 7),(5, 9),(6, 10),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(4, 7),(5, 9),(6, 10),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 8),(4, 6),(5, 9),(7, 10),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(4, 6),(5, 9),(7, 10),(7, 11)]⟩,
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 8),(4, 5),(6, 9),(7, 10),(7, 11)],[],[(1, 8),(1, 2),(0, 2),(0, 3),(0, 4),(0, 5),(1, 3),(1, 6),(4, 5),(6, 9),(7, 10),(7, 11)]⟩]
theorem R009N055 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,true,false,false,false,false]] 11 [11,11,10,10,9,8,5,4,4,4,0] [0,0,1,1,1,2,0,1,1,1,0] [2,2,2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R009N055plans <;> decide +kernel
def R009N056plans : List Cert := [
.peel ⟨[(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(1, 3),(1, 6),(1, 7),(4, 8),(5, 9),(6, 10),(7, 11)],[],[(4, 8),(0, 4),(0, 2),(0, 3),(0, 5),(1, 2),(1, 3),(1, 6),(1, 7),(5, 9),(6, 10),(7, 11)]⟩]
theorem R009N056 : EFLQuadHall.Node [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,true,false,false,false,false,false]] 11 [11,11,10,10,9,9,4,4,4,4,0] [0,0,1,1,1,1,1,1,1,1,0] [2,2,2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R009N056plans <;> decide +kernel
end EFLQuadHallTree
