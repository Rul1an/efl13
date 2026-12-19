module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B302
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R297 : EFLQuadHall.rootGood [10,10,1,1,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R297N000
def R298N000plans : List Cert := [
]
theorem R298N000 : EFLQuadHall.Node [] 13 [11,2,2,2,2,2,1,1,1,0,0,0,0] [11,2,2,2,2,2,1,1,1,0,0,0,0] [11,2,2,2,2,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R298N000plans <;> decide +kernel
theorem R298 : EFLQuadHall.rootGood [11,2,2,2,2,2,1,1,1,0,0,0,0] := EFLQuadHall.root R298N000
def R299N000plans : List Cert := [
]
theorem R299N000 : EFLQuadHall.Node [] 13 [11,3,2,2,2,2,1,1,0,0,0,0,0] [11,3,2,2,2,2,1,1,0,0,0,0,0] [11,3,2,2,2,2,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R299N000plans <;> decide +kernel
theorem R299 : EFLQuadHall.rootGood [11,3,2,2,2,2,1,1,0,0,0,0,0] := EFLQuadHall.root R299N000
def R300N000plans : List Cert := [
]
theorem R300N000 : EFLQuadHall.Node [] 13 [11,3,3,2,2,2,1,0,0,0,0,0,0] [11,3,3,2,2,2,1,0,0,0,0,0,0] [11,3,3,2,2,2,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R300N000plans <;> decide +kernel
theorem R300 : EFLQuadHall.rootGood [11,3,3,2,2,2,1,0,0,0,0,0,0] := EFLQuadHall.root R300N000
def R301N000plans : List Cert := [
]
theorem R301N000 : EFLQuadHall.Node [] 13 [11,3,3,3,2,2,0,0,0,0,0,0,0] [11,3,3,3,2,2,0,0,0,0,0,0,0] [11,3,3,3,2,2,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R301N000plans <;> decide +kernel
end EFLQuadHallTree
