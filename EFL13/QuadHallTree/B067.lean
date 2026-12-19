module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R010N039plans : List Cert := [
]
theorem R010N039 : EFLQuadHall.Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,true,true,true,false,false,false,false,false,false]] 11 [12,11,11,11,11,8,4,4,4,0,0] [3,0,0,0,0,2,1,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N039plans <;> decide +kernel
def R010N040plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 8),(1, 9),(1, 10),(2, 3),(2, 7),(4, 7),(5, 6)],[],[(1, 8),(1, 2),(1, 9),(1, 10),(2, 3),(0, 3),(0, 4),(0, 5),(0, 6),(2, 7),(4, 7),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 8),(1, 9),(1, 10),(2, 3),(2, 7),(4, 5),(6, 7)],[],[(1, 8),(1, 2),(1, 9),(1, 10),(2, 3),(0, 3),(0, 4),(0, 5),(0, 6),(2, 7),(4, 5),(6, 7)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 8),(1, 9),(1, 10),(2, 3),(2, 4),(5, 7),(6, 7)],[],[(1, 8),(1, 2),(1, 9),(1, 10),(2, 3),(0, 3),(0, 4),(0, 5),(0, 6),(2, 4),(5, 7),(6, 7)]⟩]
theorem R010N040 : EFLQuadHall.Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,false,true,true,true,false,false]] 11 [13,10,10,10,10,8,5,5,5,0,0] [2,1,1,1,1,2,0,0,0,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N040plans <;> decide +kernel
def R010N041plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 7),(1, 8),(1, 9),(2, 3),(2, 7),(4, 10),(5, 6)],[],[(1, 8),(1, 2),(1, 7),(1, 9),(2, 3),(0, 3),(0, 4),(0, 5),(0, 6),(2, 7),(4, 10),(5, 6)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 7),(1, 8),(1, 9),(2, 3),(2, 7),(4, 5),(6, 10)],[],[(1, 8),(1, 2),(1, 7),(1, 9),(2, 3),(0, 3),(0, 4),(0, 5),(0, 6),(2, 7),(4, 5),(6, 10)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 7),(1, 8),(1, 9),(2, 3),(2, 4),(5, 10),(6, 7)],[],[(1, 8),(1, 2),(1, 7),(1, 9),(2, 3),(0, 3),(0, 4),(0, 5),(0, 6),(2, 4),(5, 10),(6, 7)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 7),(1, 8),(1, 9),(2, 3),(2, 4),(5, 7),(6, 10)],[],[(1, 8),(1, 2),(1, 7),(1, 9),(2, 3),(0, 3),(0, 4),(0, 5),(0, 6),(2, 4),(5, 7),(6, 10)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 7),(1, 8),(1, 9),(2, 3),(2, 4),(5, 6),(7, 10)],[],[(1, 8),(1, 2),(1, 7),(1, 9),(2, 3),(0, 3),(0, 4),(0, 5),(0, 6),(2, 4),(5, 6),(7, 10)]⟩]
theorem R010N041 : EFLQuadHall.Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false]] 11 [13,10,10,10,10,9,5,5,4,0,0] [2,1,1,1,1,1,0,0,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N041plans <;> decide +kernel
def R010N042plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 8),(1, 9),(2, 4),(2, 7),(5, 10),(6, 7)],[],[(1, 8),(1, 2),(1, 3),(0, 3),(0, 4),(0, 5),(0, 6),(1, 9),(2, 4),(2, 7),(5, 10),(6, 7)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 8),(1, 9),(2, 4),(2, 7),(5, 7),(6, 10)],[],[(1, 8),(1, 2),(1, 3),(0, 3),(0, 4),(0, 5),(0, 6),(1, 9),(2, 4),(2, 7),(5, 7),(6, 10)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 8),(1, 9),(2, 4),(2, 7),(5, 6),(7, 10)],[],[(1, 8),(1, 2),(1, 3),(0, 3),(0, 4),(0, 5),(0, 6),(1, 9),(2, 4),(2, 7),(5, 6),(7, 10)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 8),(1, 9),(2, 4),(2, 5),(6, 7),(7, 10)],[],[(1, 8),(1, 2),(1, 3),(0, 3),(0, 4),(0, 5),(0, 6),(1, 9),(2, 4),(2, 5),(6, 7),(7, 10)]⟩]
theorem R010N042 : EFLQuadHall.Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false]] 11 [13,11,10,10,10,8,5,5,4,0,0] [2,0,1,1,1,2,0,0,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N042plans <;> decide +kernel
def R010N043plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 7),(1, 8),(2, 4),(2, 7),(5, 9),(6, 10)],[],[(1, 8),(1, 2),(1, 3),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(2, 4),(2, 7),(5, 9),(6, 10)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 7),(1, 8),(2, 4),(2, 5),(6, 9),(7, 10)],[],[(1, 8),(1, 2),(1, 3),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(2, 4),(2, 5),(6, 9),(7, 10)]⟩]
theorem R010N043 : EFLQuadHall.Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,true,false,false,false,false]] 11 [13,11,10,10,10,9,5,4,4,0,0] [2,0,1,1,1,1,0,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N043plans <;> decide +kernel
def R010N044plans : List Cert := [
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(1, 8),(2, 5),(2, 7),(6, 9),(7, 10)],[],[(1, 8),(1, 2),(1, 3),(0, 3),(0, 4),(0, 5),(0, 6),(1, 4),(2, 5),(2, 7),(6, 9),(7, 10)]⟩,
.peel ⟨[(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(1, 8),(2, 5),(2, 6),(7, 9),(7, 10)],[],[(1, 8),(1, 2),(1, 3),(0, 3),(0, 4),(0, 5),(0, 6),(1, 4),(2, 5),(2, 6),(7, 9),(7, 10)]⟩]
theorem R010N044 : EFLQuadHall.Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,true,false,false,false,false]] 11 [13,11,11,10,10,8,5,4,4,0,0] [2,0,0,1,1,2,0,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N044plans <;> decide +kernel
def R010N045plans : List Cert := [
]
theorem R010N045 : EFLQuadHall.Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,true,false,false,false,false,false]] 11 [13,11,11,10,10,9,4,4,4,0,0] [2,0,0,1,1,1,1,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N045plans <;> decide +kernel
def R010N046plans : List Cert := [
]
theorem R010N046 : EFLQuadHall.Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] 11 [13,11,11,11,10,8,4,4,4,0,0] [2,0,0,0,1,2,1,1,1,0,0] [3,2,2,2,2,2,1,1,1,0,0] := by
  apply leaf _ _ _ _ _ R010N046plans <;> decide +kernel
end EFLQuadHallTree
