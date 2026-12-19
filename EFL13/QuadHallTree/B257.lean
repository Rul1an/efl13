module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R115N000plans : List Cert := [
]
theorem R115N000 : EFLQuadHall.Node [] 13 [7,4,4,3,3,2,1,0,0,0,0,0,0] [7,4,4,3,3,2,1,0,0,0,0,0,0] [7,4,4,3,3,2,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R115N000plans <;> decide +kernel
theorem R115 : EFLQuadHall.rootGood [7,4,4,3,3,2,1,0,0,0,0,0,0] := EFLQuadHall.root R115N000
def R116N000plans : List Cert := [
]
theorem R116N000 : EFLQuadHall.Node [] 13 [7,4,4,3,3,3,0,0,0,0,0,0,0] [7,4,4,3,3,3,0,0,0,0,0,0,0] [7,4,4,3,3,3,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R116N000plans <;> decide +kernel
theorem R116 : EFLQuadHall.rootGood [7,4,4,3,3,3,0,0,0,0,0,0,0] := EFLQuadHall.root R116N000
def R117N000plans : List Cert := [
]
theorem R117N000 : EFLQuadHall.Node [] 13 [7,4,4,4,2,1,1,1,0,0,0,0,0] [7,4,4,4,2,1,1,1,0,0,0,0,0] [7,4,4,4,2,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R117N000plans <;> decide +kernel
theorem R117 : EFLQuadHall.rootGood [7,4,4,4,2,1,1,1,0,0,0,0,0] := EFLQuadHall.root R117N000
def R118N000plans : List Cert := [
]
theorem R118N000 : EFLQuadHall.Node [] 13 [7,4,4,4,3,1,1,0,0,0,0,0,0] [7,4,4,4,3,1,1,0,0,0,0,0,0] [7,4,4,4,3,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R118N000plans <;> decide +kernel
theorem R118 : EFLQuadHall.rootGood [7,4,4,4,3,1,1,0,0,0,0,0,0] := EFLQuadHall.root R118N000
end EFLQuadHallTree
