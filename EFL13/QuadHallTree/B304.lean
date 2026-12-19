module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B303
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R301 : EFLQuadHall.rootGood [11,3,3,3,2,2,0,0,0,0,0,0,0] := EFLQuadHall.root R301N000
def R302N000plans : List Cert := [
]
theorem R302N000 : EFLQuadHall.Node [] 13 [11,4,2,2,2,1,1,1,0,0,0,0,0] [11,4,2,2,2,1,1,1,0,0,0,0,0] [11,4,2,2,2,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R302N000plans <;> decide +kernel
theorem R302 : EFLQuadHall.rootGood [11,4,2,2,2,1,1,1,0,0,0,0,0] := EFLQuadHall.root R302N000
def R303N000plans : List Cert := [
]
theorem R303N000 : EFLQuadHall.Node [] 13 [11,4,3,2,2,1,1,0,0,0,0,0,0] [11,4,3,2,2,1,1,0,0,0,0,0,0] [11,4,3,2,2,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R303N000plans <;> decide +kernel
theorem R303 : EFLQuadHall.rootGood [11,4,3,2,2,1,1,0,0,0,0,0,0] := EFLQuadHall.root R303N000
def R304N000plans : List Cert := [
]
theorem R304N000 : EFLQuadHall.Node [] 13 [11,4,3,3,2,1,0,0,0,0,0,0,0] [11,4,3,3,2,1,0,0,0,0,0,0,0] [11,4,3,3,2,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R304N000plans <;> decide +kernel
theorem R304 : EFLQuadHall.rootGood [11,4,3,3,2,1,0,0,0,0,0,0,0] := EFLQuadHall.root R304N000
def R305N000plans : List Cert := [
]
theorem R305N000 : EFLQuadHall.Node [] 13 [11,4,3,3,3,0,0,0,0,0,0,0,0] [11,4,3,3,3,0,0,0,0,0,0,0,0] [11,4,3,3,3,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R305N000plans <;> decide +kernel
end EFLQuadHallTree
