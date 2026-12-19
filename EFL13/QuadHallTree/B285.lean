module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B284
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R225 : EFLQuadHall.rootGood [9,5,2,2,2,2,1,1,0,0,0,0,0] := EFLQuadHall.root R225N000
def R226N000plans : List Cert := [
]
theorem R226N000 : EFLQuadHall.Node [] 13 [9,5,3,2,2,2,1,0,0,0,0,0,0] [9,5,3,2,2,2,1,0,0,0,0,0,0] [9,5,3,2,2,2,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R226N000plans <;> decide +kernel
theorem R226 : EFLQuadHall.rootGood [9,5,3,2,2,2,1,0,0,0,0,0,0] := EFLQuadHall.root R226N000
def R227N000plans : List Cert := [
]
theorem R227N000 : EFLQuadHall.Node [] 13 [9,5,3,3,2,2,0,0,0,0,0,0,0] [9,5,3,3,2,2,0,0,0,0,0,0,0] [9,5,3,3,2,2,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R227N000plans <;> decide +kernel
theorem R227 : EFLQuadHall.rootGood [9,5,3,3,2,2,0,0,0,0,0,0,0] := EFLQuadHall.root R227N000
def R228N000plans : List Cert := [
]
theorem R228N000 : EFLQuadHall.Node [] 13 [9,5,4,2,2,1,1,0,0,0,0,0,0] [9,5,4,2,2,1,1,0,0,0,0,0,0] [9,5,4,2,2,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R228N000plans <;> decide +kernel
theorem R228 : EFLQuadHall.rootGood [9,5,4,2,2,1,1,0,0,0,0,0,0] := EFLQuadHall.root R228N000
def R229N000plans : List Cert := [
]
theorem R229N000 : EFLQuadHall.Node [] 13 [9,5,4,3,2,1,0,0,0,0,0,0,0] [9,5,4,3,2,1,0,0,0,0,0,0,0] [9,5,4,3,2,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R229N000plans <;> decide +kernel
end EFLQuadHallTree
