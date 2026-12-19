module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R020N028plans : List Cert := [
]
theorem R020N028 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false]] 11 [18,16,15,10,5,5,4,0,0,0,0] [3,4,1,1,0,0,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N028plans <;> decide +kernel
def R020N029plans : List Cert := [
]
theorem R020N029 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false]] 11 [18,16,15,11,5,4,4,0,0,0,0] [3,4,1,0,0,1,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N029plans <;> decide +kernel
def R020N030plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 6),(1, 7),(2, 3),(2, 4),(2, 8),(3, 4),(3, 5)],[],[(1, 6),(1, 7),(0, 1),(0, 4),(0, 2),(0, 5),(1, 3),(2, 3),(2, 4),(2, 8),(3, 4),(3, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 6),(1, 7),(2, 3),(2, 4),(2, 5),(3, 4),(3, 8)],[],[(1, 6),(1, 7),(0, 1),(0, 4),(0, 2),(0, 5),(1, 3),(2, 3),(2, 4),(2, 5),(3, 4),(3, 8)]⟩]
theorem R020N030 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false]] 11 [18,17,14,10,5,5,4,0,0,0,0] [3,3,2,1,0,0,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N030plans <;> decide +kernel
def R020N031plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 5),(1, 6),(2, 3),(2, 4),(2, 7),(3, 4),(3, 8)],[],[(1, 6),(1, 5),(0, 1),(0, 4),(0, 2),(0, 5),(1, 3),(2, 3),(2, 4),(2, 7),(3, 4),(3, 8)]⟩]
theorem R020N031 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false]] 11 [18,17,14,11,5,4,4,0,0,0,0] [3,3,2,0,0,1,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N031plans <;> decide +kernel
def R020N032plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 6),(2, 3),(2, 7),(2, 8),(3, 4),(3, 5)],[],[(1, 6),(1, 4),(0, 1),(0, 4),(0, 2),(0, 5),(1, 3),(2, 3),(2, 7),(2, 8),(3, 4),(3, 5)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 6),(2, 3),(2, 5),(2, 7),(3, 4),(3, 8)],[],[(1, 6),(1, 4),(0, 1),(0, 4),(0, 2),(0, 5),(1, 3),(2, 3),(2, 5),(2, 7),(3, 4),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 6),(2, 3),(2, 4),(2, 7),(3, 5),(3, 8)],[],[(1, 6),(1, 4),(0, 1),(0, 4),(0, 2),(0, 5),(1, 3),(2, 3),(2, 4),(2, 7),(3, 5),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 6),(2, 3),(2, 4),(2, 5),(3, 7),(3, 8)],[],[(1, 6),(1, 4),(0, 1),(0, 4),(0, 2),(0, 5),(1, 3),(2, 3),(2, 4),(2, 5),(3, 7),(3, 8)]⟩]
theorem R020N032 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false]] 11 [18,17,15,10,5,4,4,0,0,0,0] [3,3,1,1,0,1,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N032plans <;> decide +kernel
def R020N033plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 5),(2, 3),(2, 6),(2, 7),(3, 4),(3, 8)],[],[(2, 6),(2, 7),(0, 2),(0, 4),(0, 1),(0, 5),(1, 4),(1, 3),(1, 5),(2, 3),(3, 4),(3, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 6),(3, 7),(3, 8)],[],[(2, 6),(2, 4),(0, 2),(0, 4),(0, 1),(0, 5),(1, 4),(1, 3),(1, 5),(2, 3),(3, 7),(3, 8)]⟩]
theorem R020N033 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [18,17,15,11,4,4,4,0,0,0,0] [3,3,1,0,1,1,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N033plans <;> decide +kernel
def R020N034plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 6),(1, 7),(2, 3),(2, 4),(3, 4),(3, 5),(3, 8)],[],[(1, 6),(1, 7),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 3),(2, 4),(3, 4),(3, 5),(3, 8)]⟩]
theorem R020N034 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false]] 11 [19,16,14,10,5,5,4,0,0,0,0] [2,4,2,1,0,0,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N034plans <;> decide +kernel
def R020N035plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 5),(1, 2),(1, 5),(1, 6),(2, 3),(2, 4),(3, 4),(3, 7),(3, 8)],[],[(1, 6),(1, 5),(0, 1),(0, 4),(0, 2),(0, 5),(1, 2),(2, 3),(2, 4),(3, 4),(3, 7),(3, 8)]⟩]
theorem R020N035 : EFLQuadHall.Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [19,16,14,11,5,4,4,0,0,0,0] [2,4,2,0,0,1,1,0,0,0,0] [4,4,3,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R020N035plans <;> decide +kernel
end EFLQuadHallTree
