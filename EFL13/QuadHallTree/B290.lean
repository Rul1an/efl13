module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B289
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R245 : EFLQuadHall.rootGood [9,7,2,2,2,1,1,0,0,0,0,0,0] := EFLQuadHall.root R245N000
def R246N000plans : List Cert := [
]
theorem R246N000 : EFLQuadHall.Node [] 13 [9,7,3,2,2,1,0,0,0,0,0,0,0] [9,7,3,2,2,1,0,0,0,0,0,0,0] [9,7,3,2,2,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R246N000plans <;> decide +kernel
theorem R246 : EFLQuadHall.rootGood [9,7,3,2,2,1,0,0,0,0,0,0,0] := EFLQuadHall.root R246N000
def R247N000plans : List Cert := [
]
theorem R247N000 : EFLQuadHall.Node [] 13 [9,7,3,3,2,0,0,0,0,0,0,0,0] [9,7,3,3,2,0,0,0,0,0,0,0,0] [9,7,3,3,2,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R247N000plans <;> decide +kernel
theorem R247 : EFLQuadHall.rootGood [9,7,3,3,2,0,0,0,0,0,0,0,0] := EFLQuadHall.root R247N000
def R248N000plans : List Cert := [
]
theorem R248N000 : EFLQuadHall.Node [] 13 [9,7,4,2,1,1,0,0,0,0,0,0,0] [9,7,4,2,1,1,0,0,0,0,0,0,0] [9,7,4,2,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R248N000plans <;> decide +kernel
theorem R248 : EFLQuadHall.rootGood [9,7,4,2,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R248N000
def R249N000plans : List Cert := [
]
theorem R249N000 : EFLQuadHall.Node [] 13 [9,7,4,3,1,0,0,0,0,0,0,0,0] [9,7,4,3,1,0,0,0,0,0,0,0,0] [9,7,4,3,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R249N000plans <;> decide +kernel
end EFLQuadHallTree
