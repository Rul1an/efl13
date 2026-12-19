module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B277
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R197 : EFLQuadHall.rootGood [8,6,6,1,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R197N000
def R198N000plans : List Cert := [
]
theorem R198N000 : EFLQuadHall.Node [] 13 [8,7,2,2,2,1,1,1,0,0,0,0,0] [8,7,2,2,2,1,1,1,0,0,0,0,0] [8,7,2,2,2,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R198N000plans <;> decide +kernel
theorem R198 : EFLQuadHall.rootGood [8,7,2,2,2,1,1,1,0,0,0,0,0] := EFLQuadHall.root R198N000
def R199N000plans : List Cert := [
]
theorem R199N000 : EFLQuadHall.Node [] 13 [8,7,3,2,2,1,1,0,0,0,0,0,0] [8,7,3,2,2,1,1,0,0,0,0,0,0] [8,7,3,2,2,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R199N000plans <;> decide +kernel
theorem R199 : EFLQuadHall.rootGood [8,7,3,2,2,1,1,0,0,0,0,0,0] := EFLQuadHall.root R199N000
def R200N000plans : List Cert := [
]
theorem R200N000 : EFLQuadHall.Node [] 13 [8,7,3,3,2,1,0,0,0,0,0,0,0] [8,7,3,3,2,1,0,0,0,0,0,0,0] [8,7,3,3,2,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R200N000plans <;> decide +kernel
theorem R200 : EFLQuadHall.rootGood [8,7,3,3,2,1,0,0,0,0,0,0,0] := EFLQuadHall.root R200N000
def R201N000plans : List Cert := [
]
theorem R201N000 : EFLQuadHall.Node [] 13 [8,7,3,3,3,0,0,0,0,0,0,0,0] [8,7,3,3,3,0,0,0,0,0,0,0,0] [8,7,3,3,3,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R201N000plans <;> decide +kernel
end EFLQuadHallTree
