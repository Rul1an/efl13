module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B272
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R177 : EFLQuadHall.rootGood [8,5,3,2,2,2,1,1,0,0,0,0,0] := EFLQuadHall.root R177N000
def R178N000plans : List Cert := [
]
theorem R178N000 : EFLQuadHall.Node [] 13 [8,5,3,3,2,2,1,0,0,0,0,0,0] [8,5,3,3,2,2,1,0,0,0,0,0,0] [8,5,3,3,2,2,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R178N000plans <;> decide +kernel
theorem R178 : EFLQuadHall.rootGood [8,5,3,3,2,2,1,0,0,0,0,0,0] := EFLQuadHall.root R178N000
def R179N000plans : List Cert := [
]
theorem R179N000 : EFLQuadHall.Node [] 13 [8,5,3,3,3,2,0,0,0,0,0,0,0] [8,5,3,3,3,2,0,0,0,0,0,0,0] [8,5,3,3,3,2,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R179N000plans <;> decide +kernel
theorem R179 : EFLQuadHall.rootGood [8,5,3,3,3,2,0,0,0,0,0,0,0] := EFLQuadHall.root R179N000
def R180N000plans : List Cert := [
]
theorem R180N000 : EFLQuadHall.Node [] 13 [8,5,4,2,2,1,1,1,0,0,0,0,0] [8,5,4,2,2,1,1,1,0,0,0,0,0] [8,5,4,2,2,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R180N000plans <;> decide +kernel
theorem R180 : EFLQuadHall.rootGood [8,5,4,2,2,1,1,1,0,0,0,0,0] := EFLQuadHall.root R180N000
def R181N000plans : List Cert := [
]
theorem R181N000 : EFLQuadHall.Node [] 13 [8,5,4,3,2,1,1,0,0,0,0,0,0] [8,5,4,3,2,1,1,0,0,0,0,0,0] [8,5,4,3,2,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R181N000plans <;> decide +kernel
end EFLQuadHallTree
