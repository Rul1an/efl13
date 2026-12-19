module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B298
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R281 : EFLQuadHall.rootGood [10,5,5,2,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R281N000
def R282N000plans : List Cert := [
]
theorem R282N000 : EFLQuadHall.Node [] 13 [10,5,5,3,1,0,0,0,0,0,0,0,0] [10,5,5,3,1,0,0,0,0,0,0,0,0] [10,5,5,3,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R282N000plans <;> decide +kernel
theorem R282 : EFLQuadHall.rootGood [10,5,5,3,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R282N000
def R283N000plans : List Cert := [
]
theorem R283N000 : EFLQuadHall.Node [] 13 [10,6,2,2,1,1,1,1,0,0,0,0,0] [10,6,2,2,1,1,1,1,0,0,0,0,0] [10,6,2,2,1,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R283N000plans <;> decide +kernel
theorem R283 : EFLQuadHall.rootGood [10,6,2,2,1,1,1,1,0,0,0,0,0] := EFLQuadHall.root R283N000
def R284N000plans : List Cert := [
]
theorem R284N000 : EFLQuadHall.Node [] 13 [10,6,3,2,1,1,1,0,0,0,0,0,0] [10,6,3,2,1,1,1,0,0,0,0,0,0] [10,6,3,2,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R284N000plans <;> decide +kernel
theorem R284 : EFLQuadHall.rootGood [10,6,3,2,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R284N000
def R285N000plans : List Cert := [
]
theorem R285N000 : EFLQuadHall.Node [] 13 [10,6,3,3,1,1,0,0,0,0,0,0,0] [10,6,3,3,1,1,0,0,0,0,0,0,0] [10,6,3,3,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R285N000plans <;> decide +kernel
end EFLQuadHallTree
