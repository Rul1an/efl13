module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B300
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R289 : EFLQuadHall.rootGood [10,7,3,2,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R289N000
def R290N000plans : List Cert := [
]
theorem R290N000 : EFLQuadHall.Node [] 13 [10,7,3,3,1,0,0,0,0,0,0,0,0] [10,7,3,3,1,0,0,0,0,0,0,0,0] [10,7,3,3,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R290N000plans <;> decide +kernel
theorem R290 : EFLQuadHall.rootGood [10,7,3,3,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R290N000
def R291N000plans : List Cert := [
]
theorem R291N000 : EFLQuadHall.Node [] 13 [10,7,4,1,1,1,0,0,0,0,0,0,0] [10,7,4,1,1,1,0,0,0,0,0,0,0] [10,7,4,1,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R291N000plans <;> decide +kernel
theorem R291 : EFLQuadHall.rootGood [10,7,4,1,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R291N000
def R292N000plans : List Cert := [
]
theorem R292N000 : EFLQuadHall.Node [] 13 [10,7,5,1,1,0,0,0,0,0,0,0,0] [10,7,5,1,1,0,0,0,0,0,0,0,0] [10,7,5,1,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R292N000plans <;> decide +kernel
theorem R292 : EFLQuadHall.rootGood [10,7,5,1,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R292N000
def R293N000plans : List Cert := [
]
theorem R293N000 : EFLQuadHall.Node [] 13 [10,8,2,1,1,1,1,0,0,0,0,0,0] [10,8,2,1,1,1,1,0,0,0,0,0,0] [10,8,2,1,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R293N000plans <;> decide +kernel
end EFLQuadHallTree
