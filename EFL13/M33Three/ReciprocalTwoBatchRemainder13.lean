module
public import EFL13.M33Three.ReciprocalTwoBatchOddEven
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10.LastRows
open EFL13Geometry EFL13Completion Outside
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def rows := Selective.otherRows.tail.filter fun t => decide (t ∉ Selective.fourthRow)

def Solves (r : List Selective.Row) : Prop :=
  ∀ {Q : Family}, (∀ M ∈ Q, 2 ≤ M.card) → Linear Q → Covers Q →
    (∀ M ∈ Q, M.card ≤ 5) →
    (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ r → Colorable Q

theorem partition13 : rows.Nodup ∧ rows.length = 13 ∧ evenTail.length = 3 ∧
    oddTail.length = 10 ∧ rows.filter (· ∈ evenTail) = evenTail ∧
    rows.filter (· ∉ evenTail) = oddTail := by
  decide +kernel

theorem combine (left : Solves evenTail) (right : Solves oddTail) : Solves rows := by
  intro Q sz lin cov cap mem
  by_cases h : (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ evenTail
  · exact left sz lin cov cap h
  rw [← partition13.2.2.2.2.2] at right
  exact right sz lin cov cap (List.mem_filter.mpr ⟨mem,decide_eq_true h⟩)

theorem fromPanels (p : SixSwapPanels) : Solves evenTail := by
  intro Q sz lin _ cap mem
  exact tailEven p sz lin cap mem

theorem fromCross (c : ∀ v ∈ junctions, AtCross v.1 v.2) : Solves oddTail := by
  intro Q sz lin cov cap mem
  exact tailOdd c sz lin cov cap mem

end EFL13M33Three.QuadNine.Walk10.LastRows
