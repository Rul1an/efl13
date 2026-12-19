module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B310
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R329 : EFLQuadHall.rootGood [11,10,1,1,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R329N000
def R330N000plans : List Cert := [
]
theorem R330N000 : EFLQuadHall.Node [] 13 [11,11,1,1,0,0,0,0,0,0,0,0,0] [11,11,1,1,0,0,0,0,0,0,0,0,0] [11,11,1,1,0,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R330N000plans <;> decide +kernel
theorem R330 : EFLQuadHall.rootGood [11,11,1,1,0,0,0,0,0,0,0,0,0] := EFLQuadHall.root R330N000
def R331N000plans : List Cert := [
]
theorem R331N000 : EFLQuadHall.Node [] 13 [12,2,2,2,2,1,1,1,1,0,0,0,0] [12,2,2,2,2,1,1,1,1,0,0,0,0] [12,2,2,2,2,1,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R331N000plans <;> decide +kernel
theorem R331 : EFLQuadHall.rootGood [12,2,2,2,2,1,1,1,1,0,0,0,0] := EFLQuadHall.root R331N000
def R332N000plans : List Cert := [
]
theorem R332N000 : EFLQuadHall.Node [] 13 [12,3,2,2,2,1,1,1,0,0,0,0,0] [12,3,2,2,2,1,1,1,0,0,0,0,0] [12,3,2,2,2,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R332N000plans <;> decide +kernel
theorem R332 : EFLQuadHall.rootGood [12,3,2,2,2,1,1,1,0,0,0,0,0] := EFLQuadHall.root R332N000
def R333N000plans : List Cert := [
]
theorem R333N000 : EFLQuadHall.Node [] 13 [12,3,3,2,2,1,1,0,0,0,0,0,0] [12,3,3,2,2,1,1,0,0,0,0,0,0] [12,3,3,2,2,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R333N000plans <;> decide +kernel
end EFLQuadHallTree
