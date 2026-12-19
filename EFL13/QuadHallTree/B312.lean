module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B311
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R333 : EFLQuadHall.rootGood [12,3,3,2,2,1,1,0,0,0,0,0,0] := EFLQuadHall.root R333N000
def R334N000plans : List Cert := [
]
theorem R334N000 : EFLQuadHall.Node [] 13 [12,3,3,3,2,1,0,0,0,0,0,0,0] [12,3,3,3,2,1,0,0,0,0,0,0,0] [12,3,3,3,2,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R334N000plans <;> decide +kernel
theorem R334 : EFLQuadHall.rootGood [12,3,3,3,2,1,0,0,0,0,0,0,0] := EFLQuadHall.root R334N000
def R335N000plans : List Cert := [
]
theorem R335N000 : EFLQuadHall.Node [] 13 [12,3,3,3,3,0,0,0,0,0,0,0,0] [12,3,3,3,3,0,0,0,0,0,0,0,0] [12,3,3,3,3,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R335N000plans <;> decide +kernel
theorem R335 : EFLQuadHall.rootGood [12,3,3,3,3,0,0,0,0,0,0,0,0] := EFLQuadHall.root R335N000
def R336N000plans : List Cert := [
]
theorem R336N000 : EFLQuadHall.Node [] 13 [12,4,2,2,1,1,1,1,0,0,0,0,0] [12,4,2,2,1,1,1,1,0,0,0,0,0] [12,4,2,2,1,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R336N000plans <;> decide +kernel
theorem R336 : EFLQuadHall.rootGood [12,4,2,2,1,1,1,1,0,0,0,0,0] := EFLQuadHall.root R336N000
def R337N000plans : List Cert := [
]
theorem R337N000 : EFLQuadHall.Node [] 13 [12,4,3,2,1,1,1,0,0,0,0,0,0] [12,4,3,2,1,1,1,0,0,0,0,0,0] [12,4,3,2,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R337N000plans <;> decide +kernel
end EFLQuadHallTree
