module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B299
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R285 : EFLQuadHall.rootGood [10,6,3,3,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R285N000
def R286N000plans : List Cert := [
]
theorem R286N000 : EFLQuadHall.Node [] 13 [10,6,4,1,1,1,1,0,0,0,0,0,0] [10,6,4,1,1,1,1,0,0,0,0,0,0] [10,6,4,1,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R286N000plans <;> decide +kernel
theorem R286 : EFLQuadHall.rootGood [10,6,4,1,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R286N000
def R287N000plans : List Cert := [
]
theorem R287N000 : EFLQuadHall.Node [] 13 [10,6,5,1,1,1,0,0,0,0,0,0,0] [10,6,5,1,1,1,0,0,0,0,0,0,0] [10,6,5,1,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R287N000plans <;> decide +kernel
theorem R287 : EFLQuadHall.rootGood [10,6,5,1,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R287N000
def R288N000plans : List Cert := [
]
theorem R288N000 : EFLQuadHall.Node [] 13 [10,7,2,2,1,1,1,0,0,0,0,0,0] [10,7,2,2,1,1,1,0,0,0,0,0,0] [10,7,2,2,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R288N000plans <;> decide +kernel
theorem R288 : EFLQuadHall.rootGood [10,7,2,2,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R288N000
def R289N000plans : List Cert := [
]
theorem R289N000 : EFLQuadHall.Node [] 13 [10,7,3,2,1,1,0,0,0,0,0,0,0] [10,7,3,2,1,1,0,0,0,0,0,0,0] [10,7,3,2,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R289N000plans <;> decide +kernel
end EFLQuadHallTree
