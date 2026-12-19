module
public import EFL13.M33Three.LeafFourBarrier
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}

variable {a b u v : P}

theorem trio (g : TwoTwo Q a b u v) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ T ∈ Q, T.card ≤ 3) (sub : A ⊆ four a b u v)
    (high : ∀ p ∈ A, 8 ≤ d (tailPairs Q (four a b u v)) p) (large : 3 ≤ A.card) :
    A.card ≤ 3 ∧ (∃ p ∈ A, d (tailPairs Q (four a b u v)) p ≤ 8) ∧
    Range (four a b u v) (tailPairs Q (four a b u v)) A := by
  let L := four a b u v
  obtain ⟨p,hp,no⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Line).card < A.card by rw [card_insert_of_notMem (by simp [g.ab]),card_singleton]; omega)
  simp only [mem_insert,mem_singleton,not_or] at no
  have two (x) (hx : x ∈ A) (xa : x ≠ a) (xb : x ≠ b) : degree Q x = 2 := by
    have m := sub hx
    simp only [four,mem_insert,mem_singleton,xa,xb,false_or] at m
    rcases m with rfl|rfl
    · exact g.du
    exact g.dv
  have dp := two p hp no.1 no.2
  have m := blockActive lin (sub hp) dp (high p hp)
  have incl : A ⊆ ({a,b,p} : Line) := by
    intro x hx
    simp only [mem_insert,mem_singleton]
    by_cases xa : x = a
    · exact .inl xa
    by_cases xb : x = b
    · exact .inr (.inl xb)
    have z := blockActive lin (sub hx) (two x hx xa xb) (high x hx)
    exact .inr (.inr (uniqueBlock g lin cov cap (Ne.symm xa) (Ne.symm xb) (Ne.symm no.1) (Ne.symm no.2) z m))
  have n : ({a,b,p} : Line).card = 3 := by simp [g.ab,Ne.symm no.1,Ne.symm no.2]
  have rev : ({a,b,p} : Line) ⊆ A := (eq_of_subset_of_card_le incl (n.le.trans large)).ge
  have le : d (tailPairs Q L) p ≤ 13 - (2 * degree Q p + 1) :=
    (card_le_card (filter_subset_filter _ sdiff_subset)).trans (pairs_bound lin p (by omega))
  refine ⟨(card_le_card incl).trans n.le,⟨p,hp,le.trans (by omega)⟩,?_⟩
  intro q hq
  by_contra! fail
  have blockedQ : blocked Q a b q := by
    have miss (x) (hx : x ∈ A) : ({x,q} : Line) ∉ pairs Q := by
      intro t
      exact fail x hx (near.mpr (mem_sdiff.mpr ⟨t,fun z => hq ((mem_filter.mp z).2 (by simp))⟩))
    exact ⟨miss a (rev (by simp)),miss b (rev (by simp))⟩
  have aq : a ≠ q := by rintro rfl; exact hq (by simp [four])
  have bq : b ≠ q := by rintro rfl; exact hq (by simp [four])
  have eq := uniqueBlock g lin cov cap (Ne.symm no.1) (Ne.symm no.2) aq bq m blockedQ
  exact hq (eq ▸ sub hp)

end EFL13M33Three.Outside.Regular.Leaf
