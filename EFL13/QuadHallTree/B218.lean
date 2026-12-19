module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R043N000plans : List Cert := [
]
theorem R043N000 : EFLQuadHall.Node [] 13 [5,5,4,3,2,2,2,1,0,0,0,0,0] [5,5,4,3,2,2,2,1,0,0,0,0,0] [5,5,4,3,2,2,2,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R043N000plans <;> decide +kernel
theorem R043 : EFLQuadHall.rootGood [5,5,4,3,2,2,2,1,0,0,0,0,0] := EFLQuadHall.root R043N000
def R044N000plans : List Cert := [
]
theorem R044N000 : EFLQuadHall.Node [] 13 [5,5,4,3,3,2,2,0,0,0,0,0,0] [5,5,4,3,3,2,2,0,0,0,0,0,0] [5,5,4,3,3,2,2,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R044N000plans <;> decide +kernel
theorem R044 : EFLQuadHall.rootGood [5,5,4,3,3,2,2,0,0,0,0,0,0] := EFLQuadHall.root R044N000
def R045N000plans : List Cert := [
]
theorem R045N000 : EFLQuadHall.Node [] 13 [5,5,4,4,2,2,1,1,0,0,0,0,0] [5,5,4,4,2,2,1,1,0,0,0,0,0] [5,5,4,4,2,2,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R045N000plans <;> decide +kernel
theorem R045 : EFLQuadHall.rootGood [5,5,4,4,2,2,1,1,0,0,0,0,0] := EFLQuadHall.root R045N000
def R046N000plans : List Cert := [
]
theorem R046N000 : EFLQuadHall.Node [] 13 [5,5,4,4,3,2,1,0,0,0,0,0,0] [5,5,4,4,3,2,1,0,0,0,0,0,0] [5,5,4,4,3,2,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R046N000plans <;> decide +kernel
theorem R046 : EFLQuadHall.rootGood [5,5,4,4,3,2,1,0,0,0,0,0,0] := EFLQuadHall.root R046N000
end EFLQuadHallTree
