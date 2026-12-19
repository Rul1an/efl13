module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R028N003plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(1, 8),(1, 9),(2, 3),(2, 4),(2, 7),(5, 6)],[],[(1, 8),(1, 7),(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 9),(2, 3),(2, 4),(2, 7),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(1, 8),(1, 9),(2, 3),(2, 4),(2, 5),(6, 7)],[],[(1, 8),(1, 7),(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 9),(2, 3),(2, 4),(2, 5),(6, 7)]⟩]
theorem R028N003 : EFLQuadHall.Node [[true,false,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false]] 11 [12,10,10,10,10,9,5,5,0,0,0] [3,1,1,1,1,1,0,0,0,0,0] [3,2,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R028N003plans <;> decide +kernel
def R028N004plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(1, 8),(1, 9),(2, 4),(2, 5),(2, 7),(6, 7)],[],[(1, 8),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 9),(2, 4),(2, 5),(2, 7),(6, 7)]⟩]
theorem R028N004 : EFLQuadHall.Node [[true,false,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,false,true,true,false,false,false]] 11 [12,11,10,10,10,8,5,5,0,0,0] [3,0,1,1,1,2,0,0,0,0,0] [3,2,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R028N004plans <;> decide +kernel
def R028N005plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(1, 7),(1, 8),(2, 4),(2, 5),(2, 7),(6, 9)],[],[(1, 8),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(2, 4),(2, 5),(2, 7),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(1, 7),(1, 8),(2, 4),(2, 5),(2, 6),(7, 9)],[],[(1, 8),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(2, 4),(2, 5),(2, 6),(7, 9)]⟩]
theorem R028N005 : EFLQuadHall.Node [[true,false,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false]] 11 [12,11,10,10,10,9,5,4,0,0,0] [3,0,1,1,1,1,0,1,0,0,0] [3,2,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R028N005plans <;> decide +kernel
def R028N006plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 3),(1, 4),(1, 8),(2, 5),(2, 6),(2, 7),(7, 9)],[],[(1, 8),(1, 3),(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 4),(2, 5),(2, 6),(2, 7),(7, 9)]⟩]
theorem R028N006 : EFLQuadHall.Node [[true,false,true,true,true,true,false,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false]] 11 [12,11,11,10,10,8,5,4,0,0,0] [3,0,0,1,1,2,0,1,0,0,0] [3,2,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R028N006plans <;> decide +kernel
def R028N007plans : List Cert := [
]
theorem R028N007 : EFLQuadHall.Node [[true,false,true,true,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false]] 11 [12,11,11,10,10,9,4,4,0,0,0] [3,0,0,1,1,1,1,1,0,0,0] [3,2,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R028N007plans <;> decide +kernel
def R028N008plans : List Cert := [
]
theorem R028N008 : EFLQuadHall.Node [[true,false,true,true,true,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [12,11,11,11,10,8,4,4,0,0,0] [3,0,0,0,1,2,1,1,0,0,0] [3,2,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R028N008plans <;> decide +kernel
def R028N009plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 8),(1, 9),(2, 3),(2, 7),(4, 7),(5, 6)],[],[(1, 8),(1, 2),(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 9),(2, 3),(2, 7),(4, 7),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 8),(1, 9),(2, 3),(2, 7),(4, 5),(6, 7)],[],[(1, 8),(1, 2),(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 9),(2, 3),(2, 7),(4, 5),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 8),(1, 9),(2, 3),(2, 4),(5, 7),(6, 7)],[],[(1, 8),(1, 2),(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 9),(2, 3),(2, 4),(5, 7),(6, 7)]⟩]
theorem R028N009 : EFLQuadHall.Node [[true,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false]] 11 [13,10,10,10,10,8,5,5,0,0,0] [2,1,1,1,1,2,0,0,0,0,0] [3,2,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R028N009plans <;> decide +kernel
def R028N010plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 7),(1, 8),(2, 3),(2, 7),(4, 9),(5, 6)],[],[(1, 8),(1, 2),(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(2, 3),(2, 7),(4, 9),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 7),(1, 8),(2, 3),(2, 7),(4, 5),(6, 9)],[],[(1, 8),(1, 2),(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(2, 3),(2, 7),(4, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 7),(1, 8),(2, 3),(2, 4),(5, 9),(6, 7)],[],[(1, 8),(1, 2),(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(2, 3),(2, 4),(5, 9),(6, 7)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 7),(1, 8),(2, 3),(2, 4),(5, 7),(6, 9)],[],[(1, 8),(1, 2),(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(2, 3),(2, 4),(5, 7),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 7),(1, 8),(2, 3),(2, 4),(5, 6),(7, 9)],[],[(1, 8),(1, 2),(0, 1),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(2, 3),(2, 4),(5, 6),(7, 9)]⟩]
theorem R028N010 : EFLQuadHall.Node [[true,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false]] 11 [13,10,10,10,10,9,5,4,0,0,0] [2,1,1,1,1,1,0,1,0,0,0] [3,2,2,2,2,2,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R028N010plans <;> decide +kernel
end EFLQuadHallTree
