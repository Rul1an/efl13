module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R051N000plans : List Cert := [
]
theorem R051N000 : EFLQuadHall.Node [] 13 [5,5,5,4,2,2,1,0,0,0,0,0,0] [5,5,5,4,2,2,1,0,0,0,0,0,0] [5,5,5,4,2,2,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R051N000plans <;> decide +kernel
theorem R051 : EFLQuadHall.rootGood [5,5,5,4,2,2,1,0,0,0,0,0,0] := EFLQuadHall.root R051N000
def R052N000plans : List Cert := [
]
theorem R052N000 : EFLQuadHall.Node [] 13 [5,5,5,4,3,2,0,0,0,0,0,0,0] [5,5,5,4,3,2,0,0,0,0,0,0,0] [5,5,5,4,3,2,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R052N000plans <;> decide +kernel
theorem R052 : EFLQuadHall.rootGood [5,5,5,4,3,2,0,0,0,0,0,0,0] := EFLQuadHall.root R052N000
def R053N000plans : List Cert := [
]
theorem R053N000 : EFLQuadHall.Node [] 13 [5,5,5,4,4,1,0,0,0,0,0,0,0] [5,5,5,4,4,1,0,0,0,0,0,0,0] [5,5,5,4,4,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R053N000plans <;> decide +kernel
theorem R053 : EFLQuadHall.rootGood [5,5,5,4,4,1,0,0,0,0,0,0,0] := EFLQuadHall.root R053N000
def R054N000plans : List Cert := [
]
theorem R054N000 : EFLQuadHall.Node [] 13 [5,5,5,5,2,2,0,0,0,0,0,0,0] [5,5,5,5,2,2,0,0,0,0,0,0,0] [5,5,5,5,2,2,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R054N000plans <;> decide +kernel
theorem R054 : EFLQuadHall.rootGood [5,5,5,5,2,2,0,0,0,0,0,0,0] := EFLQuadHall.root R054N000
end EFLQuadHallTree
