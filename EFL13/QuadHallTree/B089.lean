module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B088
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R010N217plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 8),(2, 6),(3, 6),(4, 9),(5, 7),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 6),(3, 6),(4, 9),(5, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 8),(2, 6),(3, 6),(4, 7),(5, 9),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 6),(3, 6),(4, 7),(5, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 8),(2, 6),(3, 6),(4, 5),(7, 9),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 6),(3, 6),(4, 5),(7, 9),(7, 10)]⟩]
theorem R010N217 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,false,true,false,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,false,true,false,false,false,false,false,false]] 9 [40,36,35,32,20,16,16,0,0] [1,1,0,2,0,1,1,0,0] [2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N217plans <;> decide +kernel
def R010N218plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 8),(2, 6),(3, 5),(4, 9),(6, 7),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 6),(3, 5),(4, 9),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 8),(2, 6),(3, 5),(4, 7),(6, 9),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 6),(3, 5),(4, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 8),(2, 6),(3, 5),(4, 6),(7, 9),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 6),(3, 5),(4, 6),(7, 9),(7, 10)]⟩]
theorem R010N218 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,false,true,false,false,false,false],[false,false,false,true,false,false,false,false,false,false],[false,true,false,false,false,false,false,false,false]] 9 [40,37,34,32,20,16,16,0,0] [1,0,1,2,0,1,1,0,0] [2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N218plans <;> decide +kernel
def R010N219plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 8),(2, 6),(3, 4),(5, 9),(6, 7),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 6),(3, 4),(5, 9),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 8),(2, 6),(3, 4),(5, 7),(6, 9),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 6),(3, 4),(5, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 8),(2, 6),(3, 4),(5, 6),(7, 9),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 6),(3, 4),(5, 6),(7, 9),(7, 10)]⟩]
theorem R010N219 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,false,true,false,false,false,false],[false,false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,36,34,32,20,16,16,0,0] [0,1,1,2,0,1,1,0,0] [2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N219plans <;> decide +kernel
theorem R010N214 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,false,true,false,false,false,false],[false,false,false,true,false,false,false,false,false,false]] 10 [20,20,18,17,16,10,8,8,0,0] [1,1,1,1,2,0,1,1,0,0] [2,2,2,2,2,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,true,false,false,false,false,false,false],[false,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R010N215,R010N216,R010N217,R010N218,R010N219,True.intro⟩
def R010N220plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 8),(2, 5),(3, 9),(4, 6),(6, 7),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 5),(3, 9),(4, 6),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 8),(2, 5),(3, 6),(4, 9),(6, 7),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 5),(3, 6),(4, 9),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 8),(2, 5),(3, 6),(4, 7),(6, 9),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 5),(3, 6),(4, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 8),(2, 5),(3, 6),(4, 6),(7, 9),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 5),(3, 6),(4, 6),(7, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 8),(2, 5),(3, 4),(6, 7),(6, 9),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 5),(3, 4),(6, 7),(6, 9),(7, 10)]⟩]
theorem R010N220 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,false,true,false,false,false,false],[false,false,true,false,false,false,false,false,false,false]] 10 [20,20,19,16,16,10,8,8,0,0] [1,1,0,2,2,0,1,1,0,0] [2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N220plans <;> decide +kernel
def R010N221plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 8),(2, 3),(4, 9),(5, 6),(6, 7),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 3),(4, 9),(5, 6),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 8),(2, 3),(4, 6),(5, 9),(6, 7),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 3),(4, 6),(5, 9),(6, 7),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 8),(2, 3),(4, 6),(5, 7),(6, 9),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 3),(4, 6),(5, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 8),(2, 3),(4, 6),(5, 6),(7, 9),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 3),(4, 6),(5, 6),(7, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 8),(2, 3),(4, 5),(6, 7),(6, 9),(7, 10)],[],[(1, 8),(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(1, 5),(2, 3),(4, 5),(6, 7),(6, 9),(7, 10)]⟩]
theorem R010N221 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false,false,false]] 10 [21,20,18,16,16,10,8,8,0,0] [0,1,1,2,2,0,1,1,0,0] [2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N221plans <;> decide +kernel
theorem R010N213 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,false,true,false,false,false,false]] 11 [15,10,10,9,8,8,5,4,4,0,0] [1,1,1,1,2,2,0,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,false,false,false,false,false,false],[false,false,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R010N214,R010N220,R010N221,True.intro⟩
def R010N223plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 7),(3, 8),(4, 9),(5, 10),(6, 7)],[],[(2, 7),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 8),(4, 9),(5, 10),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 7),(3, 8),(4, 9),(5, 7),(6, 10)],[],[(2, 7),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 8),(4, 9),(5, 7),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 7),(3, 8),(4, 9),(5, 6),(7, 10)],[],[(2, 7),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 8),(4, 9),(5, 6),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 7),(3, 8),(4, 7),(5, 9),(6, 10)],[],[(2, 7),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 8),(4, 7),(5, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 7),(3, 8),(4, 5),(6, 9),(7, 10)],[],[(2, 7),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 8),(4, 5),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 7),(3, 7),(4, 8),(5, 9),(6, 10)],[],[(2, 7),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 7),(4, 8),(5, 9),(6, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 7),(3, 5),(4, 8),(6, 9),(7, 10)],[],[(2, 7),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 5),(4, 8),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 5),(1, 6),(2, 7),(3, 4),(5, 8),(6, 9),(7, 10)],[],[(2, 7),(0, 2),(0, 3),(0, 1),(0, 4),(1, 2),(1, 5),(1, 6),(3, 4),(5, 8),(6, 9),(7, 10)]⟩]
theorem R010N223 : EFLQuadHall.Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false]] 10 [20,20,18,18,17,8,8,8,0,0] [1,1,1,1,1,1,1,1,0,0] [2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N223plans <;> decide +kernel
end EFLQuadHallTree
