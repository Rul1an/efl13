module
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic
@[expose] public section

namespace EFLRank5Local
open Finset
variable {X A : Type*} [Fintype X] [DecidableEq X] [DecidableEq A] [Fintype A]

/-- Points demanding a capacity correction at the chosen pair of exterior points. -/
def hot (anchors : X → Finset A) (outside : X → ℕ) (r₂ : X → X → A → ℕ) (u v : X) : Finset X :=
  univ.filter fun y => y ≠ u ∧ y ≠ v ∧ ∃ a : A, a ∉ anchors y ∧ 8 ≤ r₂ u v a + outside y

/-- Among all distinct pairs of smallest anchor-count sum, a pair with the fewest
hot points has no hot points at all. The choice ranges over all pairs. -/
theorem no_hot (anchors : X → Finset A) (outside : X → ℕ) (r₂ : X → X → A → ℕ)
    (degree : ∀ x, (anchors x).card + outside x ≤ 7)
    (bound : ∀ u v a, r₂ u v a ≤ (if a ∈ anchors u then 1 else 0) +
      (if a ∈ anchors v then 1 else 0))
    (u v : X) (_distinct : u ≠ v)
    (least : ∀ x y, x ≠ y → (anchors u).card + (anchors v).card ≤ (anchors x).card + (anchors y).card)
    (tie : ∀ x y, x ≠ y →
      (anchors u).card + (anchors v).card = (anchors x).card + (anchors y).card →
      (hot anchors outside r₂ u v).card ≤ (hot anchors outside r₂ x y).card) :
    hot anchors outside r₂ u v = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨yu,yv,a,miss,heat⟩ := (mem_filter.mp hy).2
  have lu := least y v yv
  have lv := least u y yu.symm
  have dy := degree y
  have b := bound u v a
  have ha : a ∈ anchors u ∧ a ∈ anchors v := by
    by_cases au : a ∈ anchors u <;> by_cases av : a ∈ anchors v
    · exact ⟨au,av⟩
    all_goals
      simp only [* , ite_true, ite_false] at b
    · have := card_pos.mpr ⟨a,au⟩
      omega
    · have := card_pos.mpr ⟨a,av⟩
      omega
    · omega
  have auPos := card_pos.mpr ⟨a,ha.1⟩
  have avPos := card_pos.mpr ⟨a,ha.2⟩
  simp only [ha.1,ha.2,ite_true] at b
  have uy : (anchors u).card = 1 ∧ (anchors v).card = 1 ∧ (anchors y).card = 1 := by omega
  have allPos (x : X) : 1 ≤ (anchors x).card := by
    by_cases ex : u = x
    · simpa [← ex] using auPos
    · have := least u x ex
      omega
  have one : anchors u = {a} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr ha.1)
    (by simpa using uy.1.le)).symm
  have cold : hot anchors outside r₂ u y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨_,_,a',_,h⟩ := (mem_filter.mp hx).2
    have d := degree x
    have z := allPos x
    have b' := bound u y a'
    rw [one] at b'
    by_cases eq : a' = a
    · subst a'
      simp [miss] at b'
      omega
    · by_cases ay : a' ∈ anchors y <;> simp [eq,ay] at b' <;> omega
  have better := tie u y yu.symm (by omega)
  rw [cold,card_empty] at better
  have := card_pos.mpr ⟨y,hy⟩
  omega

end EFLRank5Local
