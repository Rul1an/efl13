module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R119N000plans : List Cert := [
]
theorem R119N000 : EFLQuadHall.Node [] 13 [7,5,2,2,2,2,2,1,1,0,0,0,0] [7,5,2,2,2,2,2,1,1,0,0,0,0] [7,5,2,2,2,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R119N000plans <;> decide +kernel
theorem R119 : EFLQuadHall.rootGood [7,5,2,2,2,2,2,1,1,0,0,0,0] := EFLQuadHall.root R119N000
def R120N000plans : List Cert := [
]
theorem R120N000 : EFLQuadHall.Node [] 13 [7,5,3,2,2,2,2,1,0,0,0,0,0] [7,5,3,2,2,2,2,1,0,0,0,0,0] [7,5,3,2,2,2,2,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R120N000plans <;> decide +kernel
theorem R120 : EFLQuadHall.rootGood [7,5,3,2,2,2,2,1,0,0,0,0,0] := EFLQuadHall.root R120N000
def R121N000plans : List Cert := [
]
theorem R121N000 : EFLQuadHall.Node [] 13 [7,5,3,3,2,2,2,0,0,0,0,0,0] [7,5,3,3,2,2,2,0,0,0,0,0,0] [7,5,3,3,2,2,2,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R121N000plans <;> decide +kernel
theorem R121 : EFLQuadHall.rootGood [7,5,3,3,2,2,2,0,0,0,0,0,0] := EFLQuadHall.root R121N000
def R122N000plans : List Cert := [
]
theorem R122N000 : EFLQuadHall.Node [] 13 [7,5,4,2,2,2,1,1,0,0,0,0,0] [7,5,4,2,2,2,1,1,0,0,0,0,0] [7,5,4,2,2,2,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R122N000plans <;> decide +kernel
theorem R122 : EFLQuadHall.rootGood [7,5,4,2,2,2,1,1,0,0,0,0,0] := EFLQuadHall.root R122N000
end EFLQuadHallTree
