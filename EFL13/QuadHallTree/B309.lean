module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B308
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R321 : EFLQuadHall.rootGood [11,7,3,2,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R321N000
def R322N000plans : List Cert := [
]
theorem R322N000 : EFLQuadHall.Node [] 13 [11,7,3,3,0,0,0,0,0,0,0,0,0] [11,7,3,3,0,0,0,0,0,0,0,0,0] [11,7,3,3,0,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R322N000plans <;> decide +kernel
theorem R322 : EFLQuadHall.rootGood [11,7,3,3,0,0,0,0,0,0,0,0,0] := EFLQuadHall.root R322N000
def R323N000plans : List Cert := [
]
theorem R323N000 : EFLQuadHall.Node [] 13 [11,7,4,1,1,0,0,0,0,0,0,0,0] [11,7,4,1,1,0,0,0,0,0,0,0,0] [11,7,4,1,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R323N000plans <;> decide +kernel
theorem R323 : EFLQuadHall.rootGood [11,7,4,1,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R323N000
def R324N000plans : List Cert := [
]
theorem R324N000 : EFLQuadHall.Node [] 13 [11,7,5,1,0,0,0,0,0,0,0,0,0] [11,7,5,1,0,0,0,0,0,0,0,0,0] [11,7,5,1,0,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R324N000plans <;> decide +kernel
theorem R324 : EFLQuadHall.rootGood [11,7,5,1,0,0,0,0,0,0,0,0,0] := EFLQuadHall.root R324N000
def R325N000plans : List Cert := [
]
theorem R325N000 : EFLQuadHall.Node [] 13 [11,8,2,1,1,1,0,0,0,0,0,0,0] [11,8,2,1,1,1,0,0,0,0,0,0,0] [11,8,2,1,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R325N000plans <;> decide +kernel
end EFLQuadHallTree
