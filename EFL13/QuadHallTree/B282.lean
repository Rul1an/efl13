module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B281
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R213 : EFLQuadHall.rootGood [9,2,2,2,2,2,2,1,1,1,0,0,0] := EFLQuadHall.root R213N000
def R214N000plans : List Cert := [
]
theorem R214N000 : EFLQuadHall.Node [] 13 [9,3,2,2,2,2,2,1,1,0,0,0,0] [9,3,2,2,2,2,2,1,1,0,0,0,0] [9,3,2,2,2,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R214N000plans <;> decide +kernel
theorem R214 : EFLQuadHall.rootGood [9,3,2,2,2,2,2,1,1,0,0,0,0] := EFLQuadHall.root R214N000
def R215N000plans : List Cert := [
]
theorem R215N000 : EFLQuadHall.Node [] 13 [9,3,3,2,2,2,2,1,0,0,0,0,0] [9,3,3,2,2,2,2,1,0,0,0,0,0] [9,3,3,2,2,2,2,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R215N000plans <;> decide +kernel
theorem R215 : EFLQuadHall.rootGood [9,3,3,2,2,2,2,1,0,0,0,0,0] := EFLQuadHall.root R215N000
def R216N000plans : List Cert := [
]
theorem R216N000 : EFLQuadHall.Node [] 13 [9,3,3,3,2,2,2,0,0,0,0,0,0] [9,3,3,3,2,2,2,0,0,0,0,0,0] [9,3,3,3,2,2,2,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R216N000plans <;> decide +kernel
theorem R216 : EFLQuadHall.rootGood [9,3,3,3,2,2,2,0,0,0,0,0,0] := EFLQuadHall.root R216N000
def R217N000plans : List Cert := [
]
theorem R217N000 : EFLQuadHall.Node [] 13 [9,4,2,2,2,2,1,1,1,0,0,0,0] [9,4,2,2,2,2,1,1,1,0,0,0,0] [9,4,2,2,2,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R217N000plans <;> decide +kernel
end EFLQuadHallTree
