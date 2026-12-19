module
public import EFL13.M33Three.LeafSharpFinish
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}

theorem single (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ x, degree Q x ≤ 4) (sep : apart Q)
    (one : degree Q p = 1) (low : ∀ x, x ≠ p → 2 ≤ degree Q x) : Colorable Q := by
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
  exact singleCovered (linear_completion lin) (covers_completion Q) (length_completion sz) high
    (by change (tri (completion Q)).card = 11; rw [same]; exact t)
    (fun x => (deg x).le.trans (top x)) (by unfold apart; simp only [same,deg]; exact sep)
    ((deg p).trans one) (fun x h => (low x h).trans (deg x).ge)

def loss (Q : Family) := ∑ x : P, (2 - degree Q x)

theorem lowLoss (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ x, degree Q x ≤ 4) (sep : apart Q)
    (small : loss Q ≤ 1) : Colorable Q := by
  by_cases low : ∀ x, 2 ≤ degree Q x
  · exact fourThree lin sz cap t top sep low
  push Not at low
  obtain ⟨x,hx⟩ := low
  have split := sum_erase_add _ (fun y => 2 - degree Q y) (mem_univ x)
  unfold loss at small
  rw [← split] at small
  refine single lin sz cap t top sep (p:=x) (by omega) ?_
  intro y ne
  have h := single_le_sum (f:=fun z => 2 - degree Q z) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨ne,mem_univ y⟩)
  omega

def LargeLoss (Q : Family) := count Q 3 = 11 → (∀ x, degree Q x ≤ 4) → apart Q → 2 ≤ loss Q

theorem nextCut (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (rest : Outstanding Q → LargeLoss Q → Colorable Q) : Colorable Q := by
  by_contra no
  apply no
  refine rest (cut lin lo hi sz cap no) ?_
  intro t top sep
  by_contra! h
  exact no (lowLoss lin sz cap t top sep (by omega))

end Sharp
end EFL13M33Three.Outside.Regular.Leaf
