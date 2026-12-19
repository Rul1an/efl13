module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B295
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R269 : EFLQuadHall.rootGood [10,4,2,2,2,1,1,1,1,0,0,0,0] := EFLQuadHall.root R269N000
def R270N000plans : List Cert := [
]
theorem R270N000 : EFLQuadHall.Node [] 13 [10,4,3,2,2,1,1,1,0,0,0,0,0] [10,4,3,2,2,1,1,1,0,0,0,0,0] [10,4,3,2,2,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R270N000plans <;> decide +kernel
theorem R270 : EFLQuadHall.rootGood [10,4,3,2,2,1,1,1,0,0,0,0,0] := EFLQuadHall.root R270N000
def R271N000plans : List Cert := [
]
theorem R271N000 : EFLQuadHall.Node [] 13 [10,4,3,3,2,1,1,0,0,0,0,0,0] [10,4,3,3,2,1,1,0,0,0,0,0,0] [10,4,3,3,2,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R271N000plans <;> decide +kernel
theorem R271 : EFLQuadHall.rootGood [10,4,3,3,2,1,1,0,0,0,0,0,0] := EFLQuadHall.root R271N000
def R272N000plans : List Cert := [
]
theorem R272N000 : EFLQuadHall.Node [] 13 [10,4,3,3,3,1,0,0,0,0,0,0,0] [10,4,3,3,3,1,0,0,0,0,0,0,0] [10,4,3,3,3,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R272N000plans <;> decide +kernel
theorem R272 : EFLQuadHall.rootGood [10,4,3,3,3,1,0,0,0,0,0,0,0] := EFLQuadHall.root R272N000
def R273N000plans : List Cert := [
]
theorem R273N000 : EFLQuadHall.Node [] 13 [10,4,4,2,1,1,1,1,0,0,0,0,0] [10,4,4,2,1,1,1,1,0,0,0,0,0] [10,4,4,2,1,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R273N000plans <;> decide +kernel
end EFLQuadHallTree
