module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R147N000plans : List Cert := [
]
theorem R147N000 : EFLQuadHall.Node [] 13 [7,7,2,2,2,2,1,1,0,0,0,0,0] [7,7,2,2,2,2,1,1,0,0,0,0,0] [7,7,2,2,2,2,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R147N000plans <;> decide +kernel
theorem R147 : EFLQuadHall.rootGood [7,7,2,2,2,2,1,1,0,0,0,0,0] := EFLQuadHall.root R147N000
def R148N000plans : List Cert := [
]
theorem R148N000 : EFLQuadHall.Node [] 13 [7,7,3,2,2,2,1,0,0,0,0,0,0] [7,7,3,2,2,2,1,0,0,0,0,0,0] [7,7,3,2,2,2,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R148N000plans <;> decide +kernel
theorem R148 : EFLQuadHall.rootGood [7,7,3,2,2,2,1,0,0,0,0,0,0] := EFLQuadHall.root R148N000
def R149N000plans : List Cert := [
]
theorem R149N000 : EFLQuadHall.Node [] 13 [7,7,3,3,2,2,0,0,0,0,0,0,0] [7,7,3,3,2,2,0,0,0,0,0,0,0] [7,7,3,3,2,2,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R149N000plans <;> decide +kernel
theorem R149 : EFLQuadHall.rootGood [7,7,3,3,2,2,0,0,0,0,0,0,0] := EFLQuadHall.root R149N000
def R150N000plans : List Cert := [
]
theorem R150N000 : EFLQuadHall.Node [] 13 [7,7,4,2,2,1,1,0,0,0,0,0,0] [7,7,4,2,2,1,1,0,0,0,0,0,0] [7,7,4,2,2,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R150N000plans <;> decide +kernel
theorem R150 : EFLQuadHall.rootGood [7,7,4,2,2,1,1,0,0,0,0,0,0] := EFLQuadHall.root R150N000
end EFLQuadHallTree
