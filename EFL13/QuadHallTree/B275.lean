module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B274
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R185 : EFLQuadHall.rootGood [8,5,5,3,2,1,0,0,0,0,0,0,0] := EFLQuadHall.root R185N000
def R186N000plans : List Cert := [
]
theorem R186N000 : EFLQuadHall.Node [] 13 [8,5,5,3,3,0,0,0,0,0,0,0,0] [8,5,5,3,3,0,0,0,0,0,0,0,0] [8,5,5,3,3,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R186N000plans <;> decide +kernel
theorem R186 : EFLQuadHall.rootGood [8,5,5,3,3,0,0,0,0,0,0,0,0] := EFLQuadHall.root R186N000
def R187N000plans : List Cert := [
]
theorem R187N000 : EFLQuadHall.Node [] 13 [8,5,5,4,1,1,0,0,0,0,0,0,0] [8,5,5,4,1,1,0,0,0,0,0,0,0] [8,5,5,4,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R187N000plans <;> decide +kernel
theorem R187 : EFLQuadHall.rootGood [8,5,5,4,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R187N000
def R188N000plans : List Cert := [
]
theorem R188N000 : EFLQuadHall.Node [] 13 [8,5,5,5,1,0,0,0,0,0,0,0,0] [8,5,5,5,1,0,0,0,0,0,0,0,0] [8,5,5,5,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R188N000plans <;> decide +kernel
theorem R188 : EFLQuadHall.rootGood [8,5,5,5,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R188N000
def R189N000plans : List Cert := [
]
theorem R189N000 : EFLQuadHall.Node [] 13 [8,6,2,2,2,1,1,1,1,0,0,0,0] [8,6,2,2,2,1,1,1,1,0,0,0,0] [8,6,2,2,2,1,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R189N000plans <;> decide +kernel
end EFLQuadHallTree
