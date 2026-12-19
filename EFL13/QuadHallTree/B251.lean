module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R091N000plans : List Cert := [
]
theorem R091N000 : EFLQuadHall.Node [] 13 [6,6,3,3,2,2,1,1,0,0,0,0,0] [6,6,3,3,2,2,1,1,0,0,0,0,0] [6,6,3,3,2,2,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R091N000plans <;> decide +kernel
theorem R091 : EFLQuadHall.rootGood [6,6,3,3,2,2,1,1,0,0,0,0,0] := EFLQuadHall.root R091N000
def R092N000plans : List Cert := [
]
theorem R092N000 : EFLQuadHall.Node [] 13 [6,6,3,3,3,2,1,0,0,0,0,0,0] [6,6,3,3,3,2,1,0,0,0,0,0,0] [6,6,3,3,3,2,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R092N000plans <;> decide +kernel
theorem R092 : EFLQuadHall.rootGood [6,6,3,3,3,2,1,0,0,0,0,0,0] := EFLQuadHall.root R092N000
def R093N000plans : List Cert := [
]
theorem R093N000 : EFLQuadHall.Node [] 13 [6,6,3,3,3,3,0,0,0,0,0,0,0] [6,6,3,3,3,3,0,0,0,0,0,0,0] [6,6,3,3,3,3,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R093N000plans <;> decide +kernel
theorem R093 : EFLQuadHall.rootGood [6,6,3,3,3,3,0,0,0,0,0,0,0] := EFLQuadHall.root R093N000
def R094N000plans : List Cert := [
]
theorem R094N000 : EFLQuadHall.Node [] 13 [6,6,4,2,2,1,1,1,1,0,0,0,0] [6,6,4,2,2,1,1,1,1,0,0,0,0] [6,6,4,2,2,1,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R094N000plans <;> decide +kernel
theorem R094 : EFLQuadHall.rootGood [6,6,4,2,2,1,1,1,1,0,0,0,0] := EFLQuadHall.root R094N000
end EFLQuadHallTree
