module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B280
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R209 : EFLQuadHall.rootGood [8,8,3,2,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R209N000
def R210N000plans : List Cert := [
]
theorem R210N000 : EFLQuadHall.Node [] 13 [8,8,3,3,1,1,0,0,0,0,0,0,0] [8,8,3,3,1,1,0,0,0,0,0,0,0] [8,8,3,3,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R210N000plans <;> decide +kernel
theorem R210 : EFLQuadHall.rootGood [8,8,3,3,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R210N000
def R211N000plans : List Cert := [
]
theorem R211N000 : EFLQuadHall.Node [] 13 [8,8,4,1,1,1,1,0,0,0,0,0,0] [8,8,4,1,1,1,1,0,0,0,0,0,0] [8,8,4,1,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R211N000plans <;> decide +kernel
theorem R211 : EFLQuadHall.rootGood [8,8,4,1,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R211N000
def R212N000plans : List Cert := [
]
theorem R212N000 : EFLQuadHall.Node [] 13 [8,8,5,1,1,1,0,0,0,0,0,0,0] [8,8,5,1,1,1,0,0,0,0,0,0,0] [8,8,5,1,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R212N000plans <;> decide +kernel
theorem R212 : EFLQuadHall.rootGood [8,8,5,1,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R212N000
def R213N000plans : List Cert := [
]
theorem R213N000 : EFLQuadHall.Node [] 13 [9,2,2,2,2,2,2,1,1,1,0,0,0] [9,2,2,2,2,2,2,1,1,1,0,0,0] [9,2,2,2,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R213N000plans <;> decide +kernel
end EFLQuadHallTree
