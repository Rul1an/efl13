module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B203
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R023N015 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false,false]] 11 [10,10,10,10,9,8,8,4,4,4,0] [1,1,1,1,1,2,2,1,1,1,0] [2,2,2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false,false],[false,false,false,false,true,false,false,false,false,false],[false,false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R023N016,R023N026,R023N037,R023N038,True.intro⟩
def R023N041plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 9),(4, 10),(5, 11),(6, 7),(6, 8),(7, 8)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 9),(4, 10),(5, 11),(6, 7),(6, 8),(7, 8)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 9),(4, 10),(5, 6),(6, 7),(7, 8),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 9),(4, 10),(5, 6),(6, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 9),(4, 6),(5, 10),(6, 7),(7, 8),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 9),(4, 6),(5, 10),(6, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 9),(4, 6),(5, 7),(6, 10),(7, 8),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 9),(4, 6),(5, 7),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 9),(4, 6),(5, 7),(6, 8),(7, 10),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 9),(4, 6),(5, 7),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 9),(4, 6),(5, 7),(6, 7),(8, 10),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 9),(4, 6),(5, 7),(6, 7),(8, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 9),(4, 6),(5, 6),(7, 8),(7, 10),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 9),(4, 6),(5, 6),(7, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 9),(4, 5),(6, 7),(6, 10),(7, 8),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 9),(4, 5),(6, 7),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 9),(4, 5),(6, 7),(6, 8),(7, 10),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 9),(4, 5),(6, 7),(6, 8),(7, 10),(8, 11)]⟩]
theorem R023N041 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false]] 9 [40,40,32,32,32,17,16,16,0] [1,1,2,2,2,0,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N041plans <;> decide +kernel
def R023N042plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 6),(4, 9),(5, 10),(6, 7),(7, 8),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 6),(4, 9),(5, 10),(6, 7),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 6),(4, 9),(5, 7),(6, 10),(7, 8),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 6),(4, 9),(5, 7),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 6),(4, 9),(5, 7),(6, 8),(7, 10),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 6),(4, 9),(5, 7),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 6),(4, 9),(5, 7),(6, 7),(8, 10),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 6),(4, 9),(5, 7),(6, 7),(8, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 6),(4, 9),(5, 6),(7, 8),(7, 10),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 6),(4, 9),(5, 6),(7, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 6),(4, 7),(5, 9),(6, 10),(7, 8),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 6),(4, 7),(5, 9),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 6),(4, 7),(5, 9),(6, 8),(7, 10),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 6),(4, 7),(5, 9),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 6),(4, 7),(5, 9),(6, 7),(8, 10),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 6),(4, 7),(5, 9),(6, 7),(8, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 6),(4, 7),(5, 8),(6, 9),(7, 10),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 6),(4, 7),(5, 8),(6, 9),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 6),(4, 7),(5, 7),(6, 9),(8, 10),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 6),(4, 7),(5, 7),(6, 9),(8, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 6),(4, 7),(5, 6),(7, 9),(8, 10),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 6),(4, 7),(5, 6),(7, 9),(8, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 6),(4, 6),(5, 9),(7, 8),(7, 10),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 6),(4, 6),(5, 9),(7, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 6),(4, 6),(5, 7),(7, 9),(8, 10),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 6),(4, 6),(5, 7),(7, 9),(8, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 6),(4, 5),(6, 9),(7, 8),(7, 10),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 6),(4, 5),(6, 9),(7, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 6),(4, 5),(6, 7),(7, 9),(8, 10),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 6),(4, 5),(6, 7),(7, 9),(8, 10),(8, 11)]⟩]
theorem R023N042 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[false,false,true,false,false,false,false,false,false]] 9 [40,40,33,32,32,16,16,16,0] [1,1,1,2,2,1,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N042plans <;> decide +kernel
def R023N043plans : List Cert := [
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 4),(5, 9),(6, 7),(6, 10),(7, 8),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 4),(5, 9),(6, 7),(6, 10),(7, 8),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 4),(5, 9),(6, 7),(6, 8),(7, 10),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 4),(5, 9),(6, 7),(6, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 4),(5, 6),(6, 9),(7, 8),(7, 10),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 4),(5, 6),(6, 9),(7, 8),(7, 10),(8, 11)]⟩,
.peel ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 2),(3, 4),(5, 6),(6, 7),(7, 9),(8, 10),(8, 11)],[],[(1, 2),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(3, 4),(5, 6),(6, 7),(7, 9),(8, 10),(8, 11)]⟩]
theorem R023N043 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,40,32,32,32,16,16,16,0] [0,1,2,2,2,1,1,1,0] [2,2,2,2,2,1,1,1,0] := by
  apply leaf _ _ _ _ _ R023N043plans <;> decide +kernel
theorem R023N040 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false]] 10 [20,20,20,16,16,16,8,8,8,0] [1,1,1,2,2,2,1,1,1,0] [2,2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,true,false,false,false],[false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R023N041,R023N042,R023N043,True.intro⟩
theorem R023N039 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false]] 11 [11,10,10,10,8,8,8,4,4,4,0] [0,1,1,1,2,2,2,1,1,1,0] [2,2,2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R023N040,True.intro⟩
theorem R023N001 : EFLQuadHall.Node [[true,true,true,true,true,false,false,false,false,false,false,false]] 12 [5,5,5,5,5,4,4,4,2,2,2,0] [1,1,1,1,1,2,2,2,1,1,1,0] [2,2,2,2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,false,true,false,false,false],[false,false,false,false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R023N002,R023N015,R023N039,True.intro⟩
theorem R023N000 : EFLQuadHall.Node [] 13 [5,2,2,2,2,2,2,2,2,1,1,1,0] [5,2,2,2,2,2,2,2,2,1,1,1,0] [5,2,2,2,2,2,2,2,2,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[true,true,true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R023N001,True.intro⟩
end EFLQuadHallTree
