module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R123N000plans : List Cert := [
]
theorem R123N000 : EFLQuadHall.Node [] 13 [7,5,4,3,2,2,1,0,0,0,0,0,0] [7,5,4,3,2,2,1,0,0,0,0,0,0] [7,5,4,3,2,2,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R123N000plans <;> decide +kernel
theorem R123 : EFLQuadHall.rootGood [7,5,4,3,2,2,1,0,0,0,0,0,0] := EFLQuadHall.root R123N000
def R124N000plans : List Cert := [
]
theorem R124N000 : EFLQuadHall.Node [] 13 [7,5,4,3,3,2,0,0,0,0,0,0,0] [7,5,4,3,3,2,0,0,0,0,0,0,0] [7,5,4,3,3,2,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R124N000plans <;> decide +kernel
theorem R124 : EFLQuadHall.rootGood [7,5,4,3,3,2,0,0,0,0,0,0,0] := EFLQuadHall.root R124N000
def R125N000plans : List Cert := [
]
theorem R125N000 : EFLQuadHall.Node [] 13 [7,5,4,4,2,1,1,0,0,0,0,0,0] [7,5,4,4,2,1,1,0,0,0,0,0,0] [7,5,4,4,2,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R125N000plans <;> decide +kernel
theorem R125 : EFLQuadHall.rootGood [7,5,4,4,2,1,1,0,0,0,0,0,0] := EFLQuadHall.root R125N000
def R126N000plans : List Cert := [
]
theorem R126N000 : EFLQuadHall.Node [] 13 [7,5,4,4,3,1,0,0,0,0,0,0,0] [7,5,4,4,3,1,0,0,0,0,0,0,0] [7,5,4,4,3,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R126N000plans <;> decide +kernel
theorem R126 : EFLQuadHall.rootGood [7,5,4,4,3,1,0,0,0,0,0,0,0] := EFLQuadHall.root R126N000
end EFLQuadHallTree
