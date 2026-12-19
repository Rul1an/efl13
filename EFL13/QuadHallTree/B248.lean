module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R079N000plans : List Cert := [
]
theorem R079N000 : EFLQuadHall.Node [] 13 [6,5,4,3,3,3,0,0,0,0,0,0,0] [6,5,4,3,3,3,0,0,0,0,0,0,0] [6,5,4,3,3,3,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R079N000plans <;> decide +kernel
theorem R079 : EFLQuadHall.rootGood [6,5,4,3,3,3,0,0,0,0,0,0,0] := EFLQuadHall.root R079N000
def R080N000plans : List Cert := [
]
theorem R080N000 : EFLQuadHall.Node [] 13 [6,5,4,4,2,1,1,1,0,0,0,0,0] [6,5,4,4,2,1,1,1,0,0,0,0,0] [6,5,4,4,2,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R080N000plans <;> decide +kernel
theorem R080 : EFLQuadHall.rootGood [6,5,4,4,2,1,1,1,0,0,0,0,0] := EFLQuadHall.root R080N000
def R081N000plans : List Cert := [
]
theorem R081N000 : EFLQuadHall.Node [] 13 [6,5,4,4,3,1,1,0,0,0,0,0,0] [6,5,4,4,3,1,1,0,0,0,0,0,0] [6,5,4,4,3,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R081N000plans <;> decide +kernel
theorem R081 : EFLQuadHall.rootGood [6,5,4,4,3,1,1,0,0,0,0,0,0] := EFLQuadHall.root R081N000
def R082N000plans : List Cert := [
]
theorem R082N000 : EFLQuadHall.Node [] 13 [6,5,5,2,2,2,1,1,0,0,0,0,0] [6,5,5,2,2,2,1,1,0,0,0,0,0] [6,5,5,2,2,2,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R082N000plans <;> decide +kernel
theorem R082 : EFLQuadHall.rootGood [6,5,5,2,2,2,1,1,0,0,0,0,0] := EFLQuadHall.root R082N000
end EFLQuadHallTree
