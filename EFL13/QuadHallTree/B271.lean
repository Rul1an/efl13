module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B270
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R169 : EFLQuadHall.rootGood [8,4,3,3,2,2,1,1,0,0,0,0,0] := EFLQuadHall.root R169N000
def R170N000plans : List Cert := [
]
theorem R170N000 : EFLQuadHall.Node [] 13 [8,4,3,3,3,2,1,0,0,0,0,0,0] [8,4,3,3,3,2,1,0,0,0,0,0,0] [8,4,3,3,3,2,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R170N000plans <;> decide +kernel
theorem R170 : EFLQuadHall.rootGood [8,4,3,3,3,2,1,0,0,0,0,0,0] := EFLQuadHall.root R170N000
def R171N000plans : List Cert := [
]
theorem R171N000 : EFLQuadHall.Node [] 13 [8,4,3,3,3,3,0,0,0,0,0,0,0] [8,4,3,3,3,3,0,0,0,0,0,0,0] [8,4,3,3,3,3,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R171N000plans <;> decide +kernel
theorem R171 : EFLQuadHall.rootGood [8,4,3,3,3,3,0,0,0,0,0,0,0] := EFLQuadHall.root R171N000
def R172N000plans : List Cert := [
]
theorem R172N000 : EFLQuadHall.Node [] 13 [8,4,4,2,2,1,1,1,1,0,0,0,0] [8,4,4,2,2,1,1,1,1,0,0,0,0] [8,4,4,2,2,1,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R172N000plans <;> decide +kernel
theorem R172 : EFLQuadHall.rootGood [8,4,4,2,2,1,1,1,1,0,0,0,0] := EFLQuadHall.root R172N000
def R173N000plans : List Cert := [
]
theorem R173N000 : EFLQuadHall.Node [] 13 [8,4,4,3,2,1,1,1,0,0,0,0,0] [8,4,4,3,2,1,1,1,0,0,0,0,0] [8,4,4,3,2,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R173N000plans <;> decide +kernel
end EFLQuadHallTree
