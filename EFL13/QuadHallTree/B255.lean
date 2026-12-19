module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R107N000plans : List Cert := [
]
theorem R107N000 : EFLQuadHall.Node [] 13 [7,3,3,2,2,2,2,2,1,0,0,0,0] [7,3,3,2,2,2,2,2,1,0,0,0,0] [7,3,3,2,2,2,2,2,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R107N000plans <;> decide +kernel
theorem R107 : EFLQuadHall.rootGood [7,3,3,2,2,2,2,2,1,0,0,0,0] := EFLQuadHall.root R107N000
def R108N000plans : List Cert := [
]
theorem R108N000 : EFLQuadHall.Node [] 13 [7,3,3,3,2,2,2,2,0,0,0,0,0] [7,3,3,3,2,2,2,2,0,0,0,0,0] [7,3,3,3,2,2,2,2,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R108N000plans <;> decide +kernel
theorem R108 : EFLQuadHall.rootGood [7,3,3,3,2,2,2,2,0,0,0,0,0] := EFLQuadHall.root R108N000
def R109N000plans : List Cert := [
]
theorem R109N000 : EFLQuadHall.Node [] 13 [7,4,2,2,2,2,2,1,1,1,0,0,0] [7,4,2,2,2,2,2,1,1,1,0,0,0] [7,4,2,2,2,2,2,1,1,1,0,0,0] := by
  apply leaf _ _ _ _ _ R109N000plans <;> decide +kernel
theorem R109 : EFLQuadHall.rootGood [7,4,2,2,2,2,2,1,1,1,0,0,0] := EFLQuadHall.root R109N000
def R110N000plans : List Cert := [
]
theorem R110N000 : EFLQuadHall.Node [] 13 [7,4,3,2,2,2,2,1,1,0,0,0,0] [7,4,3,2,2,2,2,1,1,0,0,0,0] [7,4,3,2,2,2,2,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R110N000plans <;> decide +kernel
theorem R110 : EFLQuadHall.rootGood [7,4,3,2,2,2,2,1,1,0,0,0,0] := EFLQuadHall.root R110N000
end EFLQuadHallTree
