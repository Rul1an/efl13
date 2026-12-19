module
public import EFL13.Rank5Local.Supply
@[expose] public section

namespace EFLSupplyDegrees
open Finset
variable {X C : Type} [DecidableEq X] [DecidableEq C]

set_option linter.unusedVariables false in
/-- At each positive threshold, too few points with a short colour list can fill a set
violating Hall. The bound also accommodates mandatory points and unused slots. -/
theorem degree_cuts (Y R : Finset X) (k : ℕ) (b : X → ℕ) (pool : X → Finset C)
    (rk : R.card ≤ k) (ky : k ≤ Y.card)
    (size : ∀ x ∈ Y, b x ≤ (pool x).card)
    (required : ∀ i, 0 < i → i ≤ R.card → (R.filter (fun x => b x < i)).card < i)
    (optional : ∀ i, 0 < i → i ≤ k → (Y.filter (fun x => b x < i)).card < Y.card - k + i) :
    ∀ t ⊆ Y, t.card ≤ (t.biUnion pool).card + (if t ⊆ R then 0 else Y.card-k) := by
  intro t ht
  classical
  have bad (S : Finset X) (ts : t ⊆ S) {i : ℕ} (hi : (t.biUnion pool).card < i) :
      t.card ≤ (S.filter (fun x => b x < i)).card := by
    apply card_le_card
    intro x hx
    apply mem_filter.mpr
    refine ⟨ts hx, lt_of_le_of_lt ?_ hi⟩
    exact (size x (ht hx)).trans (card_le_card (subset_biUnion_of_mem pool hx))
  by_cases tr : t ⊆ R
  · rw [ite_eq_left tr, Nat.add_zero]
    by_contra! h
    have ne : 0 < t.card := by omega
    exact (Nat.not_lt_of_ge (bad R tr h)) (required _ ne (card_le_card tr))
  · rw [ite_eq_right tr]
    by_contra! h
    let i := t.card - (Y.card - k)
    have ty := card_le_card ht
    have pos : 0 < i := by dsimp [i]; omega
    have bound : i ≤ k := by dsimp [i]; omega
    have strict : (t.biUnion pool).card < i := by dsimp [i]; omega
    have lo := bad Y ht strict
    have hi := optional i pos bound
    dsimp [i] at lo hi
    omega

open LL
/-- The two histograms involve only incidence and apply to every local six-colouring. -/
theorem geometric_cuts (H : Finset Line) (a : P) (Y R : Finset P) (k : ℕ)
    (rk : R.card ≤ k) (ky : k ≤ Y.card)
    (required : ∀ i, 0 < i → i ≤ R.card →
      (R.filter (fun x => 6 - (EFLSupplyStar.hits H a x).card < i)).card < i)
    (optional : ∀ i, 0 < i → i ≤ k →
      (Y.filter (fun x => 6 - (EFLSupplyStar.hits H a x).card < i)).card < Y.card - k + i)
    (cy : Line → Fin 6) :
    ∀ t ⊆ Y, t.card ≤ (t.biUnion (EFLSupplyStar.pool H cy a)).card +
      (if t ⊆ R then 0 else Y.card-k) :=
  degree_cuts Y R k _ _ rk ky (fun x _ => EFLSupplyStar.lower H cy a x) required optional

end EFLSupplyDegrees
