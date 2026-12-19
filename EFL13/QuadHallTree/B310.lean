module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B309
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R325 : EFLQuadHall.rootGood [11,8,2,1,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R325N000
def R326N000plans : List Cert := [
]
theorem R326N000 : EFLQuadHall.Node [] 13 [11,8,3,1,1,0,0,0,0,0,0,0,0] [11,8,3,1,1,0,0,0,0,0,0,0,0] [11,8,3,1,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R326N000plans <;> decide +kernel
theorem R326 : EFLQuadHall.rootGood [11,8,3,1,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R326N000
def R327N000plans : List Cert := [
]
theorem R327N000 : EFLQuadHall.Node [] 13 [11,9,2,1,1,0,0,0,0,0,0,0,0] [11,9,2,1,1,0,0,0,0,0,0,0,0] [11,9,2,1,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R327N000plans <;> decide +kernel
theorem R327 : EFLQuadHall.rootGood [11,9,2,1,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R327N000
def R328N000plans : List Cert := [
]
theorem R328N000 : EFLQuadHall.Node [] 13 [11,9,3,1,0,0,0,0,0,0,0,0,0] [11,9,3,1,0,0,0,0,0,0,0,0,0] [11,9,3,1,0,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R328N000plans <;> decide +kernel
theorem R328 : EFLQuadHall.rootGood [11,9,3,1,0,0,0,0,0,0,0,0,0] := EFLQuadHall.root R328N000
def R329N000plans : List Cert := [
]
theorem R329N000 : EFLQuadHall.Node [] 13 [11,10,1,1,1,0,0,0,0,0,0,0,0] [11,10,1,1,1,0,0,0,0,0,0,0,0] [11,10,1,1,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R329N000plans <;> decide +kernel
end EFLQuadHallTree
