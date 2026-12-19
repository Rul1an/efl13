module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B287
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R237 : EFLQuadHall.rootGood [9,6,3,2,2,1,1,0,0,0,0,0,0] := EFLQuadHall.root R237N000
def R238N000plans : List Cert := [
]
theorem R238N000 : EFLQuadHall.Node [] 13 [9,6,3,3,2,1,0,0,0,0,0,0,0] [9,6,3,3,2,1,0,0,0,0,0,0,0] [9,6,3,3,2,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R238N000plans <;> decide +kernel
theorem R238 : EFLQuadHall.rootGood [9,6,3,3,2,1,0,0,0,0,0,0,0] := EFLQuadHall.root R238N000
def R239N000plans : List Cert := [
]
theorem R239N000 : EFLQuadHall.Node [] 13 [9,6,3,3,3,0,0,0,0,0,0,0,0] [9,6,3,3,3,0,0,0,0,0,0,0,0] [9,6,3,3,3,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R239N000plans <;> decide +kernel
theorem R239 : EFLQuadHall.rootGood [9,6,3,3,3,0,0,0,0,0,0,0,0] := EFLQuadHall.root R239N000
def R240N000plans : List Cert := [
]
theorem R240N000 : EFLQuadHall.Node [] 13 [9,6,4,2,1,1,1,0,0,0,0,0,0] [9,6,4,2,1,1,1,0,0,0,0,0,0] [9,6,4,2,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R240N000plans <;> decide +kernel
theorem R240 : EFLQuadHall.rootGood [9,6,4,2,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R240N000
def R241N000plans : List Cert := [
]
theorem R241N000 : EFLQuadHall.Node [] 13 [9,6,4,3,1,1,0,0,0,0,0,0,0] [9,6,4,3,1,1,0,0,0,0,0,0,0] [9,6,4,3,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R241N000plans <;> decide +kernel
end EFLQuadHallTree
