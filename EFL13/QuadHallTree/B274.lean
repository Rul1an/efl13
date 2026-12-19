module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B273
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R181 : EFLQuadHall.rootGood [8,5,4,3,2,1,1,0,0,0,0,0,0] := EFLQuadHall.root R181N000
def R182N000plans : List Cert := [
]
theorem R182N000 : EFLQuadHall.Node [] 13 [8,5,4,3,3,1,0,0,0,0,0,0,0] [8,5,4,3,3,1,0,0,0,0,0,0,0] [8,5,4,3,3,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R182N000plans <;> decide +kernel
theorem R182 : EFLQuadHall.rootGood [8,5,4,3,3,1,0,0,0,0,0,0,0] := EFLQuadHall.root R182N000
def R183N000plans : List Cert := [
]
theorem R183N000 : EFLQuadHall.Node [] 13 [8,5,4,4,1,1,1,0,0,0,0,0,0] [8,5,4,4,1,1,1,0,0,0,0,0,0] [8,5,4,4,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R183N000plans <;> decide +kernel
theorem R183 : EFLQuadHall.rootGood [8,5,4,4,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R183N000
def R184N000plans : List Cert := [
]
theorem R184N000 : EFLQuadHall.Node [] 13 [8,5,5,2,2,1,1,0,0,0,0,0,0] [8,5,5,2,2,1,1,0,0,0,0,0,0] [8,5,5,2,2,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R184N000plans <;> decide +kernel
theorem R184 : EFLQuadHall.rootGood [8,5,5,2,2,1,1,0,0,0,0,0,0] := EFLQuadHall.root R184N000
def R185N000plans : List Cert := [
]
theorem R185N000 : EFLQuadHall.Node [] 13 [8,5,5,3,2,1,0,0,0,0,0,0,0] [8,5,5,3,2,1,0,0,0,0,0,0,0] [8,5,5,3,2,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R185N000plans <;> decide +kernel
end EFLQuadHallTree
