module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B283
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R221 : EFLQuadHall.rootGood [9,4,4,2,2,1,1,1,0,0,0,0,0] := EFLQuadHall.root R221N000
def R222N000plans : List Cert := [
]
theorem R222N000 : EFLQuadHall.Node [] 13 [9,4,4,3,2,1,1,0,0,0,0,0,0] [9,4,4,3,2,1,1,0,0,0,0,0,0] [9,4,4,3,2,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R222N000plans <;> decide +kernel
theorem R222 : EFLQuadHall.rootGood [9,4,4,3,2,1,1,0,0,0,0,0,0] := EFLQuadHall.root R222N000
def R223N000plans : List Cert := [
]
theorem R223N000 : EFLQuadHall.Node [] 13 [9,4,4,3,3,1,0,0,0,0,0,0,0] [9,4,4,3,3,1,0,0,0,0,0,0,0] [9,4,4,3,3,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R223N000plans <;> decide +kernel
theorem R223 : EFLQuadHall.rootGood [9,4,4,3,3,1,0,0,0,0,0,0,0] := EFLQuadHall.root R223N000
def R224N000plans : List Cert := [
]
theorem R224N000 : EFLQuadHall.Node [] 13 [9,4,4,4,1,1,1,0,0,0,0,0,0] [9,4,4,4,1,1,1,0,0,0,0,0,0] [9,4,4,4,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R224N000plans <;> decide +kernel
theorem R224 : EFLQuadHall.rootGood [9,4,4,4,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R224N000
def R225N000plans : List Cert := [
]
theorem R225N000 : EFLQuadHall.Node [] 13 [9,5,2,2,2,2,1,1,0,0,0,0,0] [9,5,2,2,2,2,1,1,0,0,0,0,0] [9,5,2,2,2,2,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R225N000plans <;> decide +kernel
end EFLQuadHallTree
