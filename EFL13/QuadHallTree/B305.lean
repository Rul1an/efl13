module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B304
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R305 : EFLQuadHall.rootGood [11,4,3,3,3,0,0,0,0,0,0,0,0] := EFLQuadHall.root R305N000
def R306N000plans : List Cert := [
]
theorem R306N000 : EFLQuadHall.Node [] 13 [11,4,4,2,1,1,1,0,0,0,0,0,0] [11,4,4,2,1,1,1,0,0,0,0,0,0] [11,4,4,2,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R306N000plans <;> decide +kernel
theorem R306 : EFLQuadHall.rootGood [11,4,4,2,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R306N000
def R307N000plans : List Cert := [
]
theorem R307N000 : EFLQuadHall.Node [] 13 [11,4,4,3,1,1,0,0,0,0,0,0,0] [11,4,4,3,1,1,0,0,0,0,0,0,0] [11,4,4,3,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R307N000plans <;> decide +kernel
theorem R307 : EFLQuadHall.rootGood [11,4,4,3,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R307N000
def R308N000plans : List Cert := [
]
theorem R308N000 : EFLQuadHall.Node [] 13 [11,5,2,2,2,1,1,0,0,0,0,0,0] [11,5,2,2,2,1,1,0,0,0,0,0,0] [11,5,2,2,2,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R308N000plans <;> decide +kernel
theorem R308 : EFLQuadHall.rootGood [11,5,2,2,2,1,1,0,0,0,0,0,0] := EFLQuadHall.root R308N000
def R309N000plans : List Cert := [
]
theorem R309N000 : EFLQuadHall.Node [] 13 [11,5,3,2,2,1,0,0,0,0,0,0,0] [11,5,3,2,2,1,0,0,0,0,0,0,0] [11,5,3,2,2,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R309N000plans <;> decide +kernel
end EFLQuadHallTree
