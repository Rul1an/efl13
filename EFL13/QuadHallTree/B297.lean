module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B296
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R273 : EFLQuadHall.rootGood [10,4,4,2,1,1,1,1,0,0,0,0,0] := EFLQuadHall.root R273N000
def R274N000plans : List Cert := [
]
theorem R274N000 : EFLQuadHall.Node [] 13 [10,4,4,3,1,1,1,0,0,0,0,0,0] [10,4,4,3,1,1,1,0,0,0,0,0,0] [10,4,4,3,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R274N000plans <;> decide +kernel
theorem R274 : EFLQuadHall.rootGood [10,4,4,3,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R274N000
def R275N000plans : List Cert := [
]
theorem R275N000 : EFLQuadHall.Node [] 13 [10,5,2,2,2,1,1,1,0,0,0,0,0] [10,5,2,2,2,1,1,1,0,0,0,0,0] [10,5,2,2,2,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R275N000plans <;> decide +kernel
theorem R275 : EFLQuadHall.rootGood [10,5,2,2,2,1,1,1,0,0,0,0,0] := EFLQuadHall.root R275N000
def R276N000plans : List Cert := [
]
theorem R276N000 : EFLQuadHall.Node [] 13 [10,5,3,2,2,1,1,0,0,0,0,0,0] [10,5,3,2,2,1,1,0,0,0,0,0,0] [10,5,3,2,2,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R276N000plans <;> decide +kernel
theorem R276 : EFLQuadHall.rootGood [10,5,3,2,2,1,1,0,0,0,0,0,0] := EFLQuadHall.root R276N000
def R277N000plans : List Cert := [
]
theorem R277N000 : EFLQuadHall.Node [] 13 [10,5,3,3,2,1,0,0,0,0,0,0,0] [10,5,3,3,2,1,0,0,0,0,0,0,0] [10,5,3,3,2,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R277N000plans <;> decide +kernel
end EFLQuadHallTree
