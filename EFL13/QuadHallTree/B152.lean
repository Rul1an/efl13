module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B149
public import EFL13.QuadHallTree.B150
public import EFL13.QuadHallTree.B151
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R015N168plans : List Cert := [
]
theorem R015N168 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [26,21,19,16,12,8,8,0,0,0] [2,0,0,2,0,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N168plans <;> decide +kernel
def R015N169plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 8),(3, 6),(4, 9),(5, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 8),(3, 6),(4, 9),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 8),(3, 6),(4, 6),(5, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 8),(3, 6),(4, 6),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 8),(3, 6),(4, 5),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 8),(3, 6),(4, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 8),(3, 5),(4, 6),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 8),(3, 5),(4, 6),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 8),(3, 4),(5, 6),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 8),(3, 4),(5, 6),(6, 9)]⟩]
theorem R015N169 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false]] 10 [27,20,18,16,12,9,8,0,0,0] [1,1,1,2,0,0,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N169plans <;> decide +kernel
def R015N170plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 6),(3, 6),(4, 8),(5, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 6),(3, 6),(4, 8),(5, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 6),(3, 5),(4, 8),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 6),(3, 5),(4, 8),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 6),(3, 4),(5, 8),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 6),(3, 4),(5, 8),(6, 9)]⟩]
theorem R015N170 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [27,20,18,17,12,8,8,0,0,0] [1,1,1,1,0,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N170plans <;> decide +kernel
def R015N171plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 5),(3, 6),(4, 8),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 5),(3, 6),(4, 8),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 5),(3, 4),(6, 8),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 5),(3, 4),(6, 8),(6, 9)]⟩]
theorem R015N171 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [27,20,19,16,12,8,8,0,0,0] [1,1,0,2,0,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N171plans <;> decide +kernel
def R015N172plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(3, 6),(5, 8),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(3, 6),(5, 8),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(3, 5),(6, 8),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(3, 5),(6, 8),(6, 9)]⟩]
theorem R015N172 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [27,21,18,16,12,8,8,0,0,0] [1,0,1,2,0,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N172plans <;> decide +kernel
theorem R015N161 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [19,13,10,9,8,6,4,4,0,0,0] [2,2,1,1,2,0,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,true,false,false,false],[false,false,false,true,false,true,false,false,false,false],[false,false,true,false,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R015N162,R015N163,R015N164,R015N165,R015N166,R015N167,R015N168,R015N169,R015N170,R015N171,R015N172,True.intro⟩
def R015N173plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 4),(2, 8),(2, 9),(3, 5),(3, 6),(5, 6)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 8),(2, 9),(3, 5),(3, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 4),(2, 5),(2, 8),(3, 5),(3, 6),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 5),(2, 8),(3, 5),(3, 6),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 8),(3, 5),(5, 6),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 8),(3, 5),(5, 6),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 6),(5, 8),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 6),(5, 8),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 4),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 5),(6, 8),(6, 9)],[],[(0, 7),(0, 4),(0, 1),(0, 2),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(3, 5),(6, 8),(6, 9)]⟩]
theorem R015N173 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,13,11,8,8,6,4,4,0,0,0] [2,2,0,2,2,0,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N173plans <;> decide +kernel
theorem R015N144 : EFLQuadHall.Node [[true,true,false,true,false,false,true,false,false,false,false,false]] 12 [9,9,6,5,4,4,3,2,2,0,0,0] [3,3,3,1,2,2,0,1,1,0,0,0] [4,4,3,2,2,2,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,false,false,true,true,false,false,false],[false,false,false,true,true,false,true,false,false,false,false],[false,false,true,false,false,false,true,true,false,false,false],[false,false,true,true,false,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,false,true,true,false,false,false],[false,true,false,true,false,false,true,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false],[true,false,false,true,false,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,true,false,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R015N145,R015N146,R015N147,R015N148,R015N149,R015N150,R015N151,R015N152,R015N153,R015N154,R015N155,R015N156,R015N157,R015N158,R015N159,R015N160,R015N161,R015N173,True.intro⟩
end EFLQuadHallTree
