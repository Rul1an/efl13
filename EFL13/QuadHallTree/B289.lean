module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B288
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R241 : EFLQuadHall.rootGood [9,6,4,3,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R241N000
def R242N000plans : List Cert := [
]
theorem R242N000 : EFLQuadHall.Node [] 13 [9,6,5,2,1,1,0,0,0,0,0,0,0] [9,6,5,2,1,1,0,0,0,0,0,0,0] [9,6,5,2,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R242N000plans <;> decide +kernel
theorem R242 : EFLQuadHall.rootGood [9,6,5,2,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R242N000
def R243N000plans : List Cert := [
]
theorem R243N000 : EFLQuadHall.Node [] 13 [9,6,5,3,1,0,0,0,0,0,0,0,0] [9,6,5,3,1,0,0,0,0,0,0,0,0] [9,6,5,3,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R243N000plans <;> decide +kernel
theorem R243 : EFLQuadHall.rootGood [9,6,5,3,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R243N000
def R244N000plans : List Cert := [
]
theorem R244N000 : EFLQuadHall.Node [] 13 [9,6,6,1,1,1,0,0,0,0,0,0,0] [9,6,6,1,1,1,0,0,0,0,0,0,0] [9,6,6,1,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R244N000plans <;> decide +kernel
theorem R244 : EFLQuadHall.rootGood [9,6,6,1,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R244N000
def R245N000plans : List Cert := [
]
theorem R245N000 : EFLQuadHall.Node [] 13 [9,7,2,2,2,1,1,0,0,0,0,0,0] [9,7,2,2,2,1,1,0,0,0,0,0,0] [9,7,2,2,2,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R245N000plans <;> decide +kernel
end EFLQuadHallTree
