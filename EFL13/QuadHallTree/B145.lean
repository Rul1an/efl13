module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B141
public import EFL13.QuadHallTree.B142
public import EFL13.QuadHallTree.B143
public import EFL13.QuadHallTree.B144
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R015N112plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(2, 6),(5, 8),(6, 9)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 3),(2, 4),(2, 6),(5, 8),(6, 9)]⟩]
theorem R015N112 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false]] 10 [31,21,18,17,12,8,8,0,0,0] [0,0,1,1,0,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N112plans <;> decide +kernel
def R015N113plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 5),(2, 3),(2, 4),(2, 5),(6, 8),(6, 9)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 5),(2, 3),(2, 4),(2, 5),(6, 8),(6, 9)]⟩]
theorem R015N113 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [31,21,19,16,12,8,8,0,0,0] [0,0,0,2,0,1,1,0,0,0] [3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N113plans <;> decide +kernel
theorem R015N099 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [17,15,10,9,8,6,4,4,0,0,0] [3,1,1,1,2,0,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,false,true,true,false,false,false],[false,false,true,false,false,true,true,false,false,false],[false,false,true,true,false,true,false,false,false,false],[false,true,false,false,false,true,true,false,false,false],[false,true,false,true,false,true,false,false,false,false],[false,true,true,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,false,true,false,true,false,false,false,false],[true,false,true,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R015N100,R015N101,R015N102,R015N103,R015N104,R015N105,R015N106,R015N107,R015N108,R015N109,R015N110,R015N111,R015N112,R015N113,True.intro⟩
def R015N114plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 4),(2, 5),(2, 8),(2, 9),(3, 6),(5, 6)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 4),(2, 5),(2, 8),(2, 9),(3, 6),(5, 6)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 4),(2, 5),(2, 6),(2, 8),(3, 5),(6, 9)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 4),(2, 5),(2, 6),(2, 8),(3, 5),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(2, 8),(5, 6),(6, 9)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 4),(2, 3),(2, 5),(2, 8),(5, 6),(6, 9)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 7),(1, 2),(1, 3),(1, 4),(2, 3),(2, 5),(2, 6),(5, 8),(6, 9)],[],[(0, 7),(0, 3),(0, 1),(0, 4),(1, 3),(1, 2),(1, 4),(2, 3),(2, 5),(2, 6),(5, 8),(6, 9)]⟩]
theorem R015N114 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [17,15,11,8,8,6,4,4,0,0,0] [3,1,0,2,2,0,1,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N114plans <;> decide +kernel
theorem R015N082 : EFLQuadHall.Node [[true,false,true,true,false,false,true,false,false,false,false,false]] 12 [9,8,7,5,4,4,3,2,2,0,0,0] [3,4,2,1,2,2,0,1,1,0,0,0] [4,4,3,2,2,2,1,1,1,0,0,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,true,false,false,true,true,false,false,false],[false,false,false,true,true,false,true,false,false,false,false],[false,false,true,false,false,false,true,true,false,false,false],[false,false,true,true,false,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,false,true,true,false,false,false],[false,true,false,true,false,false,true,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false],[true,false,false,true,false,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,true,false,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R015N083,R015N084,R015N085,R015N086,R015N087,R015N088,R015N089,R015N090,R015N091,R015N092,R015N093,R015N094,R015N095,R015N096,R015N097,R015N098,R015N099,R015N114,True.intro⟩
def R015N116plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 7),(1, 8),(1, 9),(2, 3),(2, 4),(2, 5),(2, 6),(3, 6)],[],[(1, 7),(1, 8),(0, 1),(0, 3),(0, 4),(0, 5),(1, 9),(2, 3),(2, 4),(2, 5),(2, 6),(3, 6)]⟩]
theorem R015N116 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false]] 11 [16,14,10,10,8,5,5,5,0,0,0] [4,2,1,1,2,0,0,0,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N116plans <;> decide +kernel
def R015N117plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(1, 8),(2, 3),(2, 4),(2, 6),(2, 9),(3, 5)],[],[(1, 7),(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 8),(2, 3),(2, 4),(2, 6),(2, 9),(3, 5)]⟩,
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 6),(1, 7),(1, 8),(2, 3),(2, 4),(2, 5),(2, 9),(3, 6)],[],[(1, 7),(1, 6),(0, 1),(0, 3),(0, 4),(0, 5),(1, 8),(2, 3),(2, 4),(2, 5),(2, 9),(3, 6)]⟩]
theorem R015N117 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false]] 11 [16,14,10,10,9,5,5,4,0,0,0] [4,2,1,1,1,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N117plans <;> decide +kernel
def R015N118plans : List Cert := [
.peel ⟨[(0, 1),(0, 3),(0, 4),(0, 5),(1, 4),(1, 7),(1, 8),(2, 3),(2, 5),(2, 6),(2, 9),(3, 6)],[],[(1, 7),(1, 4),(0, 1),(0, 3),(0, 4),(0, 5),(1, 8),(2, 3),(2, 5),(2, 6),(2, 9),(3, 6)]⟩]
theorem R015N118 : EFLQuadHall.Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false,false]] 11 [16,14,11,10,8,5,5,4,0,0,0] [4,2,0,1,2,0,0,1,0,0,0] [4,3,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R015N118plans <;> decide +kernel
end EFLQuadHallTree
