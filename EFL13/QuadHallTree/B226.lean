module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B225
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R056N041plans : List Cert := [
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 8),(2, 7),(3, 9),(4, 10),(5, 11),(6, 7)],[(8, 9),(10, 11)],(0, 1),[0,7,1,3,4,5]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 8),(2, 7),(3, 9),(4, 10),(5, 7),(6, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,1,3,4,6]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 8),(2, 7),(3, 9),(4, 10),(5, 6),(7, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,1,3,4,5]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 8),(2, 7),(3, 9),(4, 7),(5, 10),(6, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,1,3,5,6]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 8),(2, 7),(3, 9),(4, 5),(6, 10),(7, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,1,3,4,6]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 8),(2, 7),(3, 7),(4, 9),(5, 10),(6, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,1,4,5,6]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 8),(2, 7),(3, 4),(5, 9),(6, 10),(7, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,1,3,5,6]⟩]
theorem R056N041 : EFLQuadHall.Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false,false],[false,false,false,false,true,false,false,false,false,false]] 10 [20,20,20,20,17,10,8,8,8,0] [1,1,1,1,1,0,1,1,1,0] [2,2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R056N041plans <;> decide +kernel
def R056N042plans : List Cert := [
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 8),(2, 3),(4, 9),(5, 10),(6, 7),(7, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,1,2,4,5]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 8),(2, 3),(4, 9),(5, 7),(6, 10),(7, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,1,2,4,6]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 8),(2, 3),(4, 9),(5, 6),(7, 10),(7, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,1,2,4,5]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 8),(2, 3),(4, 7),(5, 9),(6, 10),(7, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,1,2,5,6]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 8),(2, 3),(4, 5),(6, 9),(7, 10),(7, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,1,2,4,6]⟩]
theorem R056N042 : EFLQuadHall.Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false,false,false]] 10 [21,20,20,20,16,10,8,8,8,0] [0,1,1,1,2,0,1,1,1,0] [2,2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R056N042plans <;> decide +kernel
theorem R056N039 : EFLQuadHall.Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,false,true,false,false,false,false]] 11 [10,10,10,10,10,8,5,4,4,4,0] [1,1,1,1,1,2,0,1,1,1,0] [2,2,2,2,2,2,1,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false,false],[false,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R056N040,R056N041,R056N042,True.intro⟩
def R056N043plans : List Cert := [
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(2, 8),(3, 9),(4, 10),(5, 11),(6, 7)],[(8, 9),(10, 11)],(0, 1),[0,7,2,3,4,5]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(2, 8),(3, 9),(4, 10),(5, 7),(6, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,2,3,4,6]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(2, 8),(3, 9),(4, 10),(5, 6),(7, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,2,3,4,5]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(2, 8),(3, 9),(4, 7),(5, 10),(6, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,2,3,5,6]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(2, 8),(3, 9),(4, 5),(6, 10),(7, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,2,3,4,6]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(2, 8),(3, 7),(4, 9),(5, 10),(6, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,2,4,5,6]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(2, 8),(3, 4),(5, 9),(6, 10),(7, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,2,3,5,6]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(2, 7),(3, 8),(4, 9),(5, 10),(6, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,3,4,5,6]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 7),(2, 3),(4, 8),(5, 9),(6, 10),(7, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,2,4,5,6]⟩]
theorem R056N043 : EFLQuadHall.Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false]] 11 [10,10,10,10,10,9,4,4,4,4,0] [1,1,1,1,1,1,1,1,1,1,0] [2,2,2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R056N043plans <;> decide +kernel
def R056N044plans : List Cert := [
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(3, 8),(4, 9),(5, 10),(6, 7),(7, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,1,3,4,5]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(3, 8),(4, 9),(5, 7),(6, 10),(7, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,1,3,4,6]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(3, 8),(4, 9),(5, 6),(7, 10),(7, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,1,3,4,5]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(3, 8),(4, 7),(5, 9),(6, 10),(7, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,1,3,5,6]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(3, 8),(4, 5),(6, 9),(7, 10),(7, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,1,3,4,6]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(3, 7),(4, 8),(5, 9),(6, 10),(7, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,1,4,5,6]⟩,
.hall ⟨[(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(1, 2),(3, 4),(5, 8),(6, 9),(7, 10),(7, 11)],[(8, 9),(10, 11)],(0, 1),[0,7,1,3,5,6]⟩]
theorem R056N044 : EFLQuadHall.Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false]] 11 [11,10,10,10,10,8,4,4,4,4,0] [0,1,1,1,1,2,1,1,1,1,0] [2,2,2,2,2,2,1,1,1,1,0] := by
  apply leaf _ _ _ _ _ R056N044plans <;> decide +kernel
theorem R056N038 : EFLQuadHall.Node [[true,true,true,true,true,true,false,false,false,false,false,false]] 12 [5,5,5,5,5,5,4,2,2,2,2,0] [1,1,1,1,1,1,2,1,1,1,1,0] [2,2,2,2,2,2,2,1,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R056N039,R056N043,R056N044,True.intro⟩
theorem R056N000 : EFLQuadHall.Node [] 13 [6,2,2,2,2,2,2,2,1,1,1,1,0] [6,2,2,2,2,2,2,2,1,1,1,1,0] [6,2,2,2,2,2,2,2,1,1,1,1,0] := by
  apply EFLQuadHall.split _ _ _ _ _ _ _ _ [[true,true,false,false,false,false,false,true,true,true,true,false],[true,true,true,false,false,false,false,true,true,true,false,false],[true,true,true,true,false,false,false,true,true,false,false,false],[true,true,true,true,true,false,false,true,false,false,false,false],[true,true,true,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨R056N001,R056N002,R056N006,R056N019,R056N038,True.intro⟩
theorem R056 : EFLQuadHall.rootGood [6,2,2,2,2,2,2,2,1,1,1,1,0] := EFLQuadHall.root R056N000
end EFLQuadHallTree
