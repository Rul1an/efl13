module
public import EFL13.ShortEightCases.ConcreteSearchEight
@[expose] public section

namespace EFLShortEight
open Finset

def edgesFromHoles (h : Nat) : Edges :=
  ((edgeList.zipIdx).filterMap (fun x => if h.testBit x.2 then none else some x.1)).toFinset

private def smallTriangle : Block := {0,1,2}
private def smallEdges := blockEdges smallTriangle

example : checkCovers firstEdge indexedBlocks (fun _ => false)
    3 smallEdges (fun _ => 0) 1 ∅ = true := by decide +kernel

example : checkCovers firstEdge indexedBlocks
    (fun C => decide (C = {smallTriangle} ∨ C = smallEdges))
    3 smallEdges (fun _ => 4) 1 ∅ = true := by decide +kernel

example : checkCovers firstEdge indexedBlocks
    (fun C => decide (C = {smallTriangle}))
    3 smallEdges (fun _ => 4) 1 ∅ = false := by decide +kernel

example : (edgesFromHoles 131).card = 25 := by decide +kernel

end EFLShortEight
