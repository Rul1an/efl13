module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B294
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R265 : EFLQuadHall.rootGood [10,3,2,2,2,2,1,1,1,0,0,0,0] := EFLQuadHall.root R265N000
def R266N000plans : List Cert := [
]
theorem R266N000 : EFLQuadHall.Node [] 13 [10,3,3,2,2,2,1,1,0,0,0,0,0] [10,3,3,2,2,2,1,1,0,0,0,0,0] [10,3,3,2,2,2,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R266N000plans <;> decide +kernel
theorem R266 : EFLQuadHall.rootGood [10,3,3,2,2,2,1,1,0,0,0,0,0] := EFLQuadHall.root R266N000
def R267N000plans : List Cert := [
]
theorem R267N000 : EFLQuadHall.Node [] 13 [10,3,3,3,2,2,1,0,0,0,0,0,0] [10,3,3,3,2,2,1,0,0,0,0,0,0] [10,3,3,3,2,2,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R267N000plans <;> decide +kernel
theorem R267 : EFLQuadHall.rootGood [10,3,3,3,2,2,1,0,0,0,0,0,0] := EFLQuadHall.root R267N000
def R268N000plans : List Cert := [
]
theorem R268N000 : EFLQuadHall.Node [] 13 [10,3,3,3,3,2,0,0,0,0,0,0,0] [10,3,3,3,3,2,0,0,0,0,0,0,0] [10,3,3,3,3,2,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R268N000plans <;> decide +kernel
theorem R268 : EFLQuadHall.rootGood [10,3,3,3,3,2,0,0,0,0,0,0,0] := EFLQuadHall.root R268N000
def R269N000plans : List Cert := [
]
theorem R269N000 : EFLQuadHall.Node [] 13 [10,4,2,2,2,1,1,1,1,0,0,0,0] [10,4,2,2,2,1,1,1,1,0,0,0,0] [10,4,2,2,2,1,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R269N000plans <;> decide +kernel
end EFLQuadHallTree
