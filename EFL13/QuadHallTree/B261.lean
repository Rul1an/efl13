module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R131N000plans : List Cert := [
]
theorem R131N000 : EFLQuadHall.Node [] 13 [7,5,5,5,2,0,0,0,0,0,0,0,0] [7,5,5,5,2,0,0,0,0,0,0,0,0] [7,5,5,5,2,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R131N000plans <;> decide +kernel
theorem R131 : EFLQuadHall.rootGood [7,5,5,5,2,0,0,0,0,0,0,0,0] := EFLQuadHall.root R131N000
def R132N000plans : List Cert := [
]
theorem R132N000 : EFLQuadHall.Node [] 13 [7,6,2,2,2,2,1,1,1,0,0,0,0] [7,6,2,2,2,2,1,1,1,0,0,0,0] [7,6,2,2,2,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R132N000plans <;> decide +kernel
theorem R132 : EFLQuadHall.rootGood [7,6,2,2,2,2,1,1,1,0,0,0,0] := EFLQuadHall.root R132N000
def R133N000plans : List Cert := [
]
theorem R133N000 : EFLQuadHall.Node [] 13 [7,6,3,2,2,2,1,1,0,0,0,0,0] [7,6,3,2,2,2,1,1,0,0,0,0,0] [7,6,3,2,2,2,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R133N000plans <;> decide +kernel
theorem R133 : EFLQuadHall.rootGood [7,6,3,2,2,2,1,1,0,0,0,0,0] := EFLQuadHall.root R133N000
def R134N000plans : List Cert := [
]
theorem R134N000 : EFLQuadHall.Node [] 13 [7,6,3,3,2,2,1,0,0,0,0,0,0] [7,6,3,3,2,2,1,0,0,0,0,0,0] [7,6,3,3,2,2,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R134N000plans <;> decide +kernel
theorem R134 : EFLQuadHall.rootGood [7,6,3,3,2,2,1,0,0,0,0,0,0] := EFLQuadHall.root R134N000
end EFLQuadHallTree
