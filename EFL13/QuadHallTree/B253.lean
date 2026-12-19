module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R099N000plans : List Cert := [
]
theorem R099N000 : EFLQuadHall.Node [] 13 [6,6,5,3,2,1,1,0,0,0,0,0,0] [6,6,5,3,2,1,1,0,0,0,0,0,0] [6,6,5,3,2,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R099N000plans <;> decide +kernel
theorem R099 : EFLQuadHall.rootGood [6,6,5,3,2,1,1,0,0,0,0,0,0] := EFLQuadHall.root R099N000
def R100N000plans : List Cert := [
]
theorem R100N000 : EFLQuadHall.Node [] 13 [6,6,5,3,3,1,0,0,0,0,0,0,0] [6,6,5,3,3,1,0,0,0,0,0,0,0] [6,6,5,3,3,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R100N000plans <;> decide +kernel
theorem R100 : EFLQuadHall.rootGood [6,6,5,3,3,1,0,0,0,0,0,0,0] := EFLQuadHall.root R100N000
def R101N000plans : List Cert := [
]
theorem R101N000 : EFLQuadHall.Node [] 13 [6,6,5,4,1,1,1,0,0,0,0,0,0] [6,6,5,4,1,1,1,0,0,0,0,0,0] [6,6,5,4,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R101N000plans <;> decide +kernel
theorem R101 : EFLQuadHall.rootGood [6,6,5,4,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R101N000
def R102N000plans : List Cert := [
]
theorem R102N000 : EFLQuadHall.Node [] 13 [6,6,5,5,1,1,0,0,0,0,0,0,0] [6,6,5,5,1,1,0,0,0,0,0,0,0] [6,6,5,5,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R102N000plans <;> decide +kernel
theorem R102 : EFLQuadHall.rootGood [6,6,5,5,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R102N000
end EFLQuadHallTree
