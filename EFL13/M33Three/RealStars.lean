module
public import EFL13.M33Three.Select
public import EFL13.M33Three.PivotMap
public import EFL13.M33Three.Anchor0
public import EFL13.M33Three.Anchor1
public import EFL13.M33Three.Anchor2
public import EFL13.M33Three.Anchor3
public import EFL13.M33Three.Anchor4
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL13M33Stars
open EFL13Geometry EFL13RankSixCatalogue

def anchors : Fin 5 → List Nat := ![Anchor0.anchors,Anchor1.anchors,Anchor2.anchors,Anchor3.anchors,Anchor4.anchors]
def pivot : Fin 5 → Nat := ![Anchor0.pivot,Anchor1.pivot,Anchor2.pivot,Anchor3.pivot,Anchor4.pivot]
def roots : Fin 5 → List (List Nat) := ![Anchor0.roots,Anchor1.roots,Anchor2.roots,Anchor3.roots,Anchor4.roots]

private theorem checks (i : Fin 5) : (legalEdges (anchors i) (pivot i)).Nodup ∧
    distinctEdges (legalEdges (anchors i) (pivot i)) (pivot i) = true := by
  revert i
  decide +kernel

/-- The selected matching is read directly from the actual triple membership of Q. -/
def selected (i : Fin 5) (Q : Family) :=
  (legalEdges (anchors i) (pivot i)).filter (chosen Q (pivot i))

def starCore (i : Fin 5) (Q : Family) := decoded (core (anchors i) (pivot i) (selected i Q))

theorem real_star (i : Fin 5) (Q : Family) (lin : Linear Q) :
    ∃ target ∈ roots i, ∃ e : Equiv.Perm (Fin 13), permFamily e (starCore i Q) = decoded target := by
  have dis := chosen_disjoint Q lin _ _ (checks i).1 (checks i).2
  have ok : ∃ w, accepts (anchors i) (pivot i) (roots i) (selected i Q) w = true := by
    fin_cases i <;> first | exact Anchor0.complete _ dis | exact Anchor1.complete _ dis |
      exact Anchor2.complete _ dis | exact Anchor3.complete _ dis | exact Anchor4.complete _ dis
  obtain ⟨_,h⟩ := ok
  exact realizes h

end EFL13M33Stars
