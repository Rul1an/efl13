module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B137
public import EFL13.QuadHallTree.B138
public import EFL13.QuadHallTree.B139
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R015N071plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 4),(2, 6),(2, 8),(2, 9),(3, 5),(3, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 5),(1, 3),(1, 2),(1, 4),(2, 6),(2, 8),(2, 9),(3, 5),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 8),(2, 9),(3, 6),(5, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 5),(1, 3),(1, 2),(1, 4),(2, 3),(2, 8),(2, 9),(3, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 6),(2, 8),(3, 6),(5, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 5),(1, 3),(1, 2),(1, 4),(2, 3),(2, 6),(2, 8),(3, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 6),(2, 8),(3, 5),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 5),(1, 3),(1, 2),(1, 4),(2, 3),(2, 6),(2, 8),(3, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(2, 8),(3, 6),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 5),(1, 3),(1, 2),(1, 4),(2, 3),(2, 5),(2, 8),(3, 6),(6, 9)]⟩]
theorem R015N071 : EFLQuadHall.Node [[true,false,false,true,true,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [17,13,11,10,8,6,4,4,0,0,0] [3,2,0,1,2,0,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N071plans <;> decide +kernel
theorem R015N053 : EFLQuadHall.Node [[true,false,false,true,true,false,true,false,false,false,false,false]] 12 [9,8,6,5,5,4,3,2,2,0,0,0] [3,4,3,1,1,2,0,1,1,0,0,0] [4,4,3,2,2,2,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,true,false,true,true,false,false,false],[false,false,true,false,false,false,true,true,false,false,false],[false,false,true,false,true,false,true,false,false,false,false],[false,false,true,true,false,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,false,true,true,false,false,false],[false,true,false,false,true,false,true,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false],[true,false,false,false,true,false,true,false,false,false,false],[true,false,true,false,false,false,true,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R015N054,R015N055,R015N056,R015N057,R015N058,R015N059,R015N060,R015N061,R015N062,R015N063,R015N064,R015N065,R015N066,R015N067,R015N068,R015N069,R015N070,R015N071,True.intro⟩
def R015N072plans : List Cert := [
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 6),(1, 3),(1, 7),(1, 8),(2, 3),(2, 4),(2, 5),(2, 9),(3, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 4),(0, 5),(0, 6),(1, 8),(2, 3),(2, 4),(2, 5),(2, 9),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 6),(1, 3),(1, 4),(1, 7),(2, 3),(2, 5),(2, 8),(2, 9),(3, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 4),(0, 5),(0, 6),(1, 4),(2, 3),(2, 5),(2, 8),(2, 9),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 6),(1, 3),(1, 4),(1, 5),(2, 3),(2, 7),(2, 8),(2, 9),(3, 6)],[],[(2, 7),(2, 3),(1, 3),(1, 4),(0, 1),(0, 4),(0, 5),(0, 6),(1, 5),(2, 8),(2, 9),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 6),(1, 2),(1, 7),(1, 8),(2, 3),(2, 4),(2, 9),(3, 5),(3, 6)],[],[(1, 7),(1, 8),(0, 1),(0, 4),(0, 5),(0, 6),(1, 2),(2, 3),(2, 4),(2, 9),(3, 5),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 6),(1, 2),(1, 4),(1, 7),(2, 3),(2, 8),(2, 9),(3, 5),(3, 6)],[],[(1, 7),(1, 4),(0, 1),(0, 4),(0, 5),(0, 6),(1, 2),(2, 3),(2, 8),(2, 9),(3, 5),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 7),(2, 4),(2, 8),(2, 9),(3, 5),(3, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 4),(0, 5),(0, 6),(1, 2),(2, 4),(2, 8),(2, 9),(3, 5),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 7),(2, 3),(2, 8),(2, 9),(3, 4),(5, 6)],[],[(1, 7),(1, 3),(0, 1),(0, 4),(0, 5),(0, 6),(1, 2),(2, 3),(2, 8),(2, 9),(3, 4),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 7),(2, 3),(2, 4),(2, 8),(3, 5),(6, 9)],[],[(1, 7),(1, 3),(0, 1),(0, 4),(0, 5),(0, 6),(1, 2),(2, 3),(2, 4),(2, 8),(3, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(2, 7),(2, 8),(2, 9),(3, 5),(3, 6)],[],[(2, 7),(2, 8),(1, 2),(1, 3),(0, 1),(0, 4),(0, 5),(0, 6),(1, 4),(2, 9),(3, 5),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 4),(0, 5),(0, 6),(1, 2),(1, 3),(1, 4),(2, 3),(2, 7),(2, 8),(3, 5),(6, 9)],[],[(2, 7),(2, 3),(1, 2),(1, 3),(0, 1),(0, 4),(0, 5),(0, 6),(1, 4),(2, 8),(3, 5),(6, 9)]⟩]
theorem R015N072 : EFLQuadHall.Node [[true,false,false,true,true,true,false,false,false,false,false,false]] 12 [9,8,6,5,5,5,2,2,2,0,0,0] [3,4,3,1,1,1,1,1,1,0,0,0] [4,4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N072plans <;> decide +kernel
def R015N074plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 4),(1, 5),(1, 9),(2, 3),(2, 4),(2, 5),(2, 6),(3, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 4),(1, 5),(1, 9),(2, 3),(2, 4),(2, 5),(2, 6),(3, 6)]⟩]
theorem R015N074 : EFLQuadHall.Node [[true,false,true,false,false,false,true,true,false,false,false,false],[false,false,true,true,false,false,false,true,false,false,false]] 11 [16,14,9,9,8,6,6,5,0,0,0] [4,2,1,1,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N074plans <;> decide +kernel
def R015N075plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 4),(1, 5),(1, 6),(2, 3),(2, 4),(2, 5),(2, 9),(3, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 4),(1, 5),(1, 6),(2, 3),(2, 4),(2, 5),(2, 9),(3, 6)]⟩]
theorem R015N075 : EFLQuadHall.Node [[true,false,true,false,false,false,true,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false]] 11 [16,14,9,9,9,6,6,4,0,0,0] [4,2,1,1,1,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N075plans <;> decide +kernel
def R015N076plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 3),(1, 4),(1, 9),(2, 3),(2, 4),(2, 5),(2, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 4),(1, 9),(2, 3),(2, 4),(2, 5),(2, 6),(5, 6)]⟩]
theorem R015N076 : EFLQuadHall.Node [[true,false,true,false,false,false,true,true,false,false,false,false],[false,true,true,false,false,false,false,true,false,false,false]] 11 [16,15,9,8,8,6,6,5,0,0,0] [4,1,1,2,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N076plans <;> decide +kernel
def R015N077plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 3),(1, 4),(1, 5),(2, 4),(2, 5),(2, 6),(2, 9),(3, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 4),(1, 5),(2, 4),(2, 5),(2, 6),(2, 9),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 6),(2, 9),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 6),(2, 9),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(2, 6),(6, 9)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(2, 6),(6, 9)]⟩]
theorem R015N077 : EFLQuadHall.Node [[true,false,true,false,false,false,true,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [16,15,9,9,8,6,6,4,0,0,0] [4,1,1,1,2,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N077plans <;> decide +kernel
def R015N078plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 4),(1, 9),(2, 4),(2, 5),(2, 6),(3, 5),(3, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 4),(1, 2),(1, 9),(2, 4),(2, 5),(2, 6),(3, 5),(3, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 4),(1, 9),(2, 3),(2, 5),(2, 6),(3, 5),(4, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 4),(1, 2),(1, 9),(2, 3),(2, 5),(2, 6),(3, 5),(4, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 4),(1, 9),(2, 3),(2, 5),(2, 6),(3, 4),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 4),(1, 2),(1, 9),(2, 3),(2, 5),(2, 6),(3, 4),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 7),(0, 8),(1, 2),(1, 4),(1, 9),(2, 3),(2, 4),(2, 5),(3, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 8),(1, 4),(1, 2),(1, 9),(2, 3),(2, 4),(2, 5),(3, 6),(5, 6)]⟩]
theorem R015N078 : EFLQuadHall.Node [[true,false,true,false,false,false,true,true,false,false,false,false],[true,false,true,false,false,false,false,true,false,false,false]] 11 [17,14,9,8,8,6,6,5,0,0,0] [3,2,1,2,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N078plans <;> decide +kernel
end EFLQuadHallTree
