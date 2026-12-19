module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R083N000plans : List Cert := [
]
theorem R083N000 : EFLQuadHall.Node [] 13 [6,5,5,3,2,2,1,0,0,0,0,0,0] [6,5,5,3,2,2,1,0,0,0,0,0,0] [6,5,5,3,2,2,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R083N000plans <;> decide +kernel
theorem R083 : EFLQuadHall.rootGood [6,5,5,3,2,2,1,0,0,0,0,0,0] := EFLQuadHall.root R083N000
def R084N000plans : List Cert := [
]
theorem R084N000 : EFLQuadHall.Node [] 13 [6,5,5,3,3,2,0,0,0,0,0,0,0] [6,5,5,3,3,2,0,0,0,0,0,0,0] [6,5,5,3,3,2,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R084N000plans <;> decide +kernel
theorem R084 : EFLQuadHall.rootGood [6,5,5,3,3,2,0,0,0,0,0,0,0] := EFLQuadHall.root R084N000
def R085N000plans : List Cert := [
]
theorem R085N000 : EFLQuadHall.Node [] 13 [6,5,5,4,2,1,1,0,0,0,0,0,0] [6,5,5,4,2,1,1,0,0,0,0,0,0] [6,5,5,4,2,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R085N000plans <;> decide +kernel
theorem R085 : EFLQuadHall.rootGood [6,5,5,4,2,1,1,0,0,0,0,0,0] := EFLQuadHall.root R085N000
def R086N000plans : List Cert := [
]
theorem R086N000 : EFLQuadHall.Node [] 13 [6,5,5,4,3,1,0,0,0,0,0,0,0] [6,5,5,4,3,1,0,0,0,0,0,0,0] [6,5,5,4,3,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R086N000plans <;> decide +kernel
theorem R086 : EFLQuadHall.rootGood [6,5,5,4,3,1,0,0,0,0,0,0,0] := EFLQuadHall.root R086N000
end EFLQuadHallTree
