module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B306
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R313 : EFLQuadHall.rootGood [11,5,5,2,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R313N000
def R314N000plans : List Cert := [
]
theorem R314N000 : EFLQuadHall.Node [] 13 [11,5,5,3,0,0,0,0,0,0,0,0,0] [11,5,5,3,0,0,0,0,0,0,0,0,0] [11,5,5,3,0,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R314N000plans <;> decide +kernel
theorem R314 : EFLQuadHall.rootGood [11,5,5,3,0,0,0,0,0,0,0,0,0] := EFLQuadHall.root R314N000
def R315N000plans : List Cert := [
]
theorem R315N000 : EFLQuadHall.Node [] 13 [11,6,2,2,1,1,1,0,0,0,0,0,0] [11,6,2,2,1,1,1,0,0,0,0,0,0] [11,6,2,2,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R315N000plans <;> decide +kernel
theorem R315 : EFLQuadHall.rootGood [11,6,2,2,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R315N000
def R316N000plans : List Cert := [
]
theorem R316N000 : EFLQuadHall.Node [] 13 [11,6,3,2,1,1,0,0,0,0,0,0,0] [11,6,3,2,1,1,0,0,0,0,0,0,0] [11,6,3,2,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R316N000plans <;> decide +kernel
theorem R316 : EFLQuadHall.rootGood [11,6,3,2,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R316N000
def R317N000plans : List Cert := [
]
theorem R317N000 : EFLQuadHall.Node [] 13 [11,6,3,3,1,0,0,0,0,0,0,0,0] [11,6,3,3,1,0,0,0,0,0,0,0,0] [11,6,3,3,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R317N000plans <;> decide +kernel
end EFLQuadHallTree
