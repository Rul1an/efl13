module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B314
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R345 : EFLQuadHall.rootGood [12,6,2,1,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R345N000
def R346N000plans : List Cert := [
]
theorem R346N000 : EFLQuadHall.Node [] 13 [12,6,3,1,1,1,0,0,0,0,0,0,0] [12,6,3,1,1,1,0,0,0,0,0,0,0] [12,6,3,1,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R346N000plans <;> decide +kernel
theorem R346 : EFLQuadHall.rootGood [12,6,3,1,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R346N000
def R347N000plans : List Cert := [
]
theorem R347N000 : EFLQuadHall.Node [] 13 [12,7,2,1,1,1,0,0,0,0,0,0,0] [12,7,2,1,1,1,0,0,0,0,0,0,0] [12,7,2,1,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R347N000plans <;> decide +kernel
theorem R347 : EFLQuadHall.rootGood [12,7,2,1,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R347N000
def R348N000plans : List Cert := [
]
theorem R348N000 : EFLQuadHall.Node [] 13 [12,7,3,1,1,0,0,0,0,0,0,0,0] [12,7,3,1,1,0,0,0,0,0,0,0,0] [12,7,3,1,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R348N000plans <;> decide +kernel
theorem R348 : EFLQuadHall.rootGood [12,7,3,1,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R348N000
def R349N000plans : List Cert := [
]
theorem R349N000 : EFLQuadHall.Node [] 13 [12,8,1,1,1,1,0,0,0,0,0,0,0] [12,8,1,1,1,1,0,0,0,0,0,0,0] [12,8,1,1,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R349N000plans <;> decide +kernel
end EFLQuadHallTree
