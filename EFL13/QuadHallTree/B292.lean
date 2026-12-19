module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B291
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R253 : EFLQuadHall.rootGood [9,7,7,1,0,0,0,0,0,0,0,0,0] := EFLQuadHall.root R253N000
def R254N000plans : List Cert := [
]
theorem R254N000 : EFLQuadHall.Node [] 13 [9,8,2,2,1,1,1,0,0,0,0,0,0] [9,8,2,2,1,1,1,0,0,0,0,0,0] [9,8,2,2,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R254N000plans <;> decide +kernel
theorem R254 : EFLQuadHall.rootGood [9,8,2,2,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R254N000
def R255N000plans : List Cert := [
]
theorem R255N000 : EFLQuadHall.Node [] 13 [9,8,3,2,1,1,0,0,0,0,0,0,0] [9,8,3,2,1,1,0,0,0,0,0,0,0] [9,8,3,2,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R255N000plans <;> decide +kernel
theorem R255 : EFLQuadHall.rootGood [9,8,3,2,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R255N000
def R256N000plans : List Cert := [
]
theorem R256N000 : EFLQuadHall.Node [] 13 [9,8,3,3,1,0,0,0,0,0,0,0,0] [9,8,3,3,1,0,0,0,0,0,0,0,0] [9,8,3,3,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R256N000plans <;> decide +kernel
theorem R256 : EFLQuadHall.rootGood [9,8,3,3,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R256N000
def R257N000plans : List Cert := [
]
theorem R257N000 : EFLQuadHall.Node [] 13 [9,8,4,1,1,1,0,0,0,0,0,0,0] [9,8,4,1,1,1,0,0,0,0,0,0,0] [9,8,4,1,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R257N000plans <;> decide +kernel
end EFLQuadHallTree
