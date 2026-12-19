module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B279
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R205 : EFLQuadHall.rootGood [8,7,5,3,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R205N000
def R206N000plans : List Cert := [
]
theorem R206N000 : EFLQuadHall.Node [] 13 [8,7,6,1,1,1,0,0,0,0,0,0,0] [8,7,6,1,1,1,0,0,0,0,0,0,0] [8,7,6,1,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R206N000plans <;> decide +kernel
theorem R206 : EFLQuadHall.rootGood [8,7,6,1,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R206N000
def R207N000plans : List Cert := [
]
theorem R207N000 : EFLQuadHall.Node [] 13 [8,7,7,1,1,0,0,0,0,0,0,0,0] [8,7,7,1,1,0,0,0,0,0,0,0,0] [8,7,7,1,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R207N000plans <;> decide +kernel
theorem R207 : EFLQuadHall.rootGood [8,7,7,1,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R207N000
def R208N000plans : List Cert := [
]
theorem R208N000 : EFLQuadHall.Node [] 13 [8,8,2,2,1,1,1,1,0,0,0,0,0] [8,8,2,2,1,1,1,1,0,0,0,0,0] [8,8,2,2,1,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R208N000plans <;> decide +kernel
theorem R208 : EFLQuadHall.rootGood [8,8,2,2,1,1,1,1,0,0,0,0,0] := EFLQuadHall.root R208N000
def R209N000plans : List Cert := [
]
theorem R209N000 : EFLQuadHall.Node [] 13 [8,8,3,2,1,1,1,0,0,0,0,0,0] [8,8,3,2,1,1,1,0,0,0,0,0,0] [8,8,3,2,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R209N000plans <;> decide +kernel
end EFLQuadHallTree
