module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B307
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R317 : EFLQuadHall.rootGood [11,6,3,3,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R317N000
def R318N000plans : List Cert := [
]
theorem R318N000 : EFLQuadHall.Node [] 13 [11,6,4,1,1,1,0,0,0,0,0,0,0] [11,6,4,1,1,1,0,0,0,0,0,0,0] [11,6,4,1,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R318N000plans <;> decide +kernel
theorem R318 : EFLQuadHall.rootGood [11,6,4,1,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R318N000
def R319N000plans : List Cert := [
]
theorem R319N000 : EFLQuadHall.Node [] 13 [11,6,5,1,1,0,0,0,0,0,0,0,0] [11,6,5,1,1,0,0,0,0,0,0,0,0] [11,6,5,1,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R319N000plans <;> decide +kernel
theorem R319 : EFLQuadHall.rootGood [11,6,5,1,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R319N000
def R320N000plans : List Cert := [
]
theorem R320N000 : EFLQuadHall.Node [] 13 [11,7,2,2,1,1,0,0,0,0,0,0,0] [11,7,2,2,1,1,0,0,0,0,0,0,0] [11,7,2,2,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R320N000plans <;> decide +kernel
theorem R320 : EFLQuadHall.rootGood [11,7,2,2,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R320N000
def R321N000plans : List Cert := [
]
theorem R321N000 : EFLQuadHall.Node [] 13 [11,7,3,2,1,0,0,0,0,0,0,0,0] [11,7,3,2,1,0,0,0,0,0,0,0,0] [11,7,3,2,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R321N000plans <;> decide +kernel
end EFLQuadHallTree
