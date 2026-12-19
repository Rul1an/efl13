module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B276
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R193 : EFLQuadHall.rootGood [8,6,4,2,1,1,1,1,0,0,0,0,0] := EFLQuadHall.root R193N000
def R194N000plans : List Cert := [
]
theorem R194N000 : EFLQuadHall.Node [] 13 [8,6,4,3,1,1,1,0,0,0,0,0,0] [8,6,4,3,1,1,1,0,0,0,0,0,0] [8,6,4,3,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R194N000plans <;> decide +kernel
theorem R194 : EFLQuadHall.rootGood [8,6,4,3,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R194N000
def R195N000plans : List Cert := [
]
theorem R195N000 : EFLQuadHall.Node [] 13 [8,6,5,2,1,1,1,0,0,0,0,0,0] [8,6,5,2,1,1,1,0,0,0,0,0,0] [8,6,5,2,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R195N000plans <;> decide +kernel
theorem R195 : EFLQuadHall.rootGood [8,6,5,2,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R195N000
def R196N000plans : List Cert := [
]
theorem R196N000 : EFLQuadHall.Node [] 13 [8,6,5,3,1,1,0,0,0,0,0,0,0] [8,6,5,3,1,1,0,0,0,0,0,0,0] [8,6,5,3,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R196N000plans <;> decide +kernel
theorem R196 : EFLQuadHall.rootGood [8,6,5,3,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R196N000
def R197N000plans : List Cert := [
]
theorem R197N000 : EFLQuadHall.Node [] 13 [8,6,6,1,1,1,1,0,0,0,0,0,0] [8,6,6,1,1,1,1,0,0,0,0,0,0] [8,6,6,1,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R197N000plans <;> decide +kernel
end EFLQuadHallTree
