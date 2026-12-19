module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B293
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R261 : EFLQuadHall.rootGood [9,9,3,3,0,0,0,0,0,0,0,0,0] := EFLQuadHall.root R261N000
def R262N000plans : List Cert := [
]
theorem R262N000 : EFLQuadHall.Node [] 13 [9,9,4,1,1,0,0,0,0,0,0,0,0] [9,9,4,1,1,0,0,0,0,0,0,0,0] [9,9,4,1,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R262N000plans <;> decide +kernel
theorem R262 : EFLQuadHall.rootGood [9,9,4,1,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R262N000
def R263N000plans : List Cert := [
]
theorem R263N000 : EFLQuadHall.Node [] 13 [9,9,5,1,0,0,0,0,0,0,0,0,0] [9,9,5,1,0,0,0,0,0,0,0,0,0] [9,9,5,1,0,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R263N000plans <;> decide +kernel
theorem R263 : EFLQuadHall.rootGood [9,9,5,1,0,0,0,0,0,0,0,0,0] := EFLQuadHall.root R263N000
def R264N000plans : List Cert := [
]
theorem R264N000 : EFLQuadHall.Node [] 13 [10,2,2,2,2,2,1,1,1,1,0,0,0] [10,2,2,2,2,2,1,1,1,1,0,0,0] [10,2,2,2,2,2,1,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R264N000plans <;> decide +kernel
theorem R264 : EFLQuadHall.rootGood [10,2,2,2,2,2,1,1,1,1,0,0,0] := EFLQuadHall.root R264N000
def R265N000plans : List Cert := [
]
theorem R265N000 : EFLQuadHall.Node [] 13 [10,3,2,2,2,2,1,1,1,0,0,0,0] [10,3,2,2,2,2,1,1,1,0,0,0,0] [10,3,2,2,2,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R265N000plans <;> decide +kernel
end EFLQuadHallTree
