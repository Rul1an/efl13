module
public import EFL13.M33Three.LeafPadExtend
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}
theorem isolated (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ x, degree Q x ≤ 4) (sep : apart Q)
    (zero : degree Q p = 0) (low : ∀ x, x ≠ p → 2 ≤ degree Q x) (six : Six (tri Q)) : Colorable Q := by
  have same : tri (completion Q) = tri Q := by
    ext L
    constructor
    · intro h
      obtain ⟨m,l⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨(mem_union.mp m).resolve_right ?_,l⟩
      intro bad
      have := (mem_missing.mp bad).1
      omega
    intro h
    exact mem_filter.mpr ⟨subset_completion Q (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have high (L) (l : L ∈ completion Q) : L.card ≤ 3 := by
    rcases mem_union.mp l with h|h
    · exact cap _ h
    rw [(mem_missing.mp h).1]
    decide
  have deg (x) : degree (completion Q) x = degree Q x := by unfold degree; rw [same]
  apply of_completion
  exact covered (linear_completion lin) (covers_completion Q) (length_completion sz) high
    ((deg p).trans zero) (fun x h => (low x h).trans (deg x).ge)
    (fun x => (deg x).le.trans (top x)) (by unfold apart; simp only [same,deg]; exact sep)
    (by change (tri (completion Q)).card = 11; rw [same]; exact t) (by rw [same]; exact six)
end Pad
end EFL13M33Three.Outside.Regular.Leaf
