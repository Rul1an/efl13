module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B305
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R309 : EFLQuadHall.rootGood [11,5,3,2,2,1,0,0,0,0,0,0,0] := EFLQuadHall.root R309N000
def R310N000plans : List Cert := [
]
theorem R310N000 : EFLQuadHall.Node [] 13 [11,5,3,3,2,0,0,0,0,0,0,0,0] [11,5,3,3,2,0,0,0,0,0,0,0,0] [11,5,3,3,2,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R310N000plans <;> decide +kernel
theorem R310 : EFLQuadHall.rootGood [11,5,3,3,2,0,0,0,0,0,0,0,0] := EFLQuadHall.root R310N000
def R311N000plans : List Cert := [
]
theorem R311N000 : EFLQuadHall.Node [] 13 [11,5,4,2,1,1,0,0,0,0,0,0,0] [11,5,4,2,1,1,0,0,0,0,0,0,0] [11,5,4,2,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R311N000plans <;> decide +kernel
theorem R311 : EFLQuadHall.rootGood [11,5,4,2,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R311N000
def R312N000plans : List Cert := [
]
theorem R312N000 : EFLQuadHall.Node [] 13 [11,5,4,3,1,0,0,0,0,0,0,0,0] [11,5,4,3,1,0,0,0,0,0,0,0,0] [11,5,4,3,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R312N000plans <;> decide +kernel
theorem R312 : EFLQuadHall.rootGood [11,5,4,3,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R312N000
def R313N000plans : List Cert := [
]
theorem R313N000 : EFLQuadHall.Node [] 13 [11,5,5,2,1,0,0,0,0,0,0,0,0] [11,5,5,2,1,0,0,0,0,0,0,0,0] [11,5,5,2,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R313N000plans <;> decide +kernel
end EFLQuadHallTree
