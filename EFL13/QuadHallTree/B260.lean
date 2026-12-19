module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R127N000plans : List Cert := [
]
theorem R127N000 : EFLQuadHall.Node [] 13 [7,5,5,2,2,2,1,0,0,0,0,0,0] [7,5,5,2,2,2,1,0,0,0,0,0,0] [7,5,5,2,2,2,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R127N000plans <;> decide +kernel
theorem R127 : EFLQuadHall.rootGood [7,5,5,2,2,2,1,0,0,0,0,0,0] := EFLQuadHall.root R127N000
def R128N000plans : List Cert := [
]
theorem R128N000 : EFLQuadHall.Node [] 13 [7,5,5,3,2,2,0,0,0,0,0,0,0] [7,5,5,3,2,2,0,0,0,0,0,0,0] [7,5,5,3,2,2,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R128N000plans <;> decide +kernel
theorem R128 : EFLQuadHall.rootGood [7,5,5,3,2,2,0,0,0,0,0,0,0] := EFLQuadHall.root R128N000
def R129N000plans : List Cert := [
]
theorem R129N000 : EFLQuadHall.Node [] 13 [7,5,5,4,2,1,0,0,0,0,0,0,0] [7,5,5,4,2,1,0,0,0,0,0,0,0] [7,5,5,4,2,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R129N000plans <;> decide +kernel
theorem R129 : EFLQuadHall.rootGood [7,5,5,4,2,1,0,0,0,0,0,0,0] := EFLQuadHall.root R129N000
def R130N000plans : List Cert := [
]
theorem R130N000 : EFLQuadHall.Node [] 13 [7,5,5,4,3,0,0,0,0,0,0,0,0] [7,5,5,4,3,0,0,0,0,0,0,0,0] [7,5,5,4,3,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R130N000plans <;> decide +kernel
theorem R130 : EFLQuadHall.rootGood [7,5,5,4,3,0,0,0,0,0,0,0,0] := EFLQuadHall.root R130N000
end EFLQuadHallTree
