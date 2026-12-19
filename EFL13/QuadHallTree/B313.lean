module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B312
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R337 : EFLQuadHall.rootGood [12,4,3,2,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R337N000
def R338N000plans : List Cert := [
]
theorem R338N000 : EFLQuadHall.Node [] 13 [12,4,3,3,1,1,0,0,0,0,0,0,0] [12,4,3,3,1,1,0,0,0,0,0,0,0] [12,4,3,3,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R338N000plans <;> decide +kernel
theorem R338 : EFLQuadHall.rootGood [12,4,3,3,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R338N000
def R339N000plans : List Cert := [
]
theorem R339N000 : EFLQuadHall.Node [] 13 [12,4,4,1,1,1,1,0,0,0,0,0,0] [12,4,4,1,1,1,1,0,0,0,0,0,0] [12,4,4,1,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R339N000plans <;> decide +kernel
theorem R339 : EFLQuadHall.rootGood [12,4,4,1,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R339N000
def R340N000plans : List Cert := [
]
theorem R340N000 : EFLQuadHall.Node [] 13 [12,5,2,2,1,1,1,0,0,0,0,0,0] [12,5,2,2,1,1,1,0,0,0,0,0,0] [12,5,2,2,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R340N000plans <;> decide +kernel
theorem R340 : EFLQuadHall.rootGood [12,5,2,2,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R340N000
def R341N000plans : List Cert := [
]
theorem R341N000 : EFLQuadHall.Node [] 13 [12,5,3,2,1,1,0,0,0,0,0,0,0] [12,5,3,2,1,1,0,0,0,0,0,0,0] [12,5,3,2,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R341N000plans <;> decide +kernel
end EFLQuadHallTree
