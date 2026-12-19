module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R095N000plans : List Cert := [
]
theorem R095N000 : EFLQuadHall.Node [] 13 [6,6,4,3,2,1,1,1,0,0,0,0,0] [6,6,4,3,2,1,1,1,0,0,0,0,0] [6,6,4,3,2,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R095N000plans <;> decide +kernel
theorem R095 : EFLQuadHall.rootGood [6,6,4,3,2,1,1,1,0,0,0,0,0] := EFLQuadHall.root R095N000
def R096N000plans : List Cert := [
]
theorem R096N000 : EFLQuadHall.Node [] 13 [6,6,4,3,3,1,1,0,0,0,0,0,0] [6,6,4,3,3,1,1,0,0,0,0,0,0] [6,6,4,3,3,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R096N000plans <;> decide +kernel
theorem R096 : EFLQuadHall.rootGood [6,6,4,3,3,1,1,0,0,0,0,0,0] := EFLQuadHall.root R096N000
def R097N000plans : List Cert := [
]
theorem R097N000 : EFLQuadHall.Node [] 13 [6,6,4,4,1,1,1,1,0,0,0,0,0] [6,6,4,4,1,1,1,1,0,0,0,0,0] [6,6,4,4,1,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R097N000plans <;> decide +kernel
theorem R097 : EFLQuadHall.rootGood [6,6,4,4,1,1,1,1,0,0,0,0,0] := EFLQuadHall.root R097N000
def R098N000plans : List Cert := [
]
theorem R098N000 : EFLQuadHall.Node [] 13 [6,6,5,2,2,1,1,1,0,0,0,0,0] [6,6,5,2,2,1,1,1,0,0,0,0,0] [6,6,5,2,2,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R098N000plans <;> decide +kernel
theorem R098 : EFLQuadHall.rootGood [6,6,5,2,2,1,1,1,0,0,0,0,0] := EFLQuadHall.root R098N000
end EFLQuadHallTree
