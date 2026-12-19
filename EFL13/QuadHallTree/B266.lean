module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R151N000plans : List Cert := [
]
theorem R151N000 : EFLQuadHall.Node [] 13 [7,7,4,3,2,1,0,0,0,0,0,0,0] [7,7,4,3,2,1,0,0,0,0,0,0,0] [7,7,4,3,2,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R151N000plans <;> decide +kernel
theorem R151 : EFLQuadHall.rootGood [7,7,4,3,2,1,0,0,0,0,0,0,0] := EFLQuadHall.root R151N000
def R152N000plans : List Cert := [
]
theorem R152N000 : EFLQuadHall.Node [] 13 [7,7,4,3,3,0,0,0,0,0,0,0,0] [7,7,4,3,3,0,0,0,0,0,0,0,0] [7,7,4,3,3,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R152N000plans <;> decide +kernel
theorem R152 : EFLQuadHall.rootGood [7,7,4,3,3,0,0,0,0,0,0,0,0] := EFLQuadHall.root R152N000
def R153N000plans : List Cert := [
]
theorem R153N000 : EFLQuadHall.Node [] 13 [7,7,4,4,1,1,0,0,0,0,0,0,0] [7,7,4,4,1,1,0,0,0,0,0,0,0] [7,7,4,4,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R153N000plans <;> decide +kernel
theorem R153 : EFLQuadHall.rootGood [7,7,4,4,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R153N000
def R154N000plans : List Cert := [
]
theorem R154N000 : EFLQuadHall.Node [] 13 [7,7,5,2,2,1,0,0,0,0,0,0,0] [7,7,5,2,2,1,0,0,0,0,0,0,0] [7,7,5,2,2,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R154N000plans <;> decide +kernel
theorem R154 : EFLQuadHall.rootGood [7,7,5,2,2,1,0,0,0,0,0,0,0] := EFLQuadHall.root R154N000
end EFLQuadHallTree
