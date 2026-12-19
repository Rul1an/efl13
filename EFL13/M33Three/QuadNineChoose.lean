module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Sigma
public import EFL13.M33Three.QuadNineHall
public import Mathlib.Combinatorics.Hall.Finite
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset
set_option maxHeartbeats 2200000
abbrev Ticket (r : Fin 4 → Fin 5) := Σ i : Fin 4, Fin (need (r i))

variable {X : Type} [DecidableEq X]

theorem ticketBound (r : Fin 4 → Fin 5) (S : Finset (Ticket r)) :
    S.card ≤ ∑ i : Fin 4, ask (decide (i ∈ S.image Sigma.fst)) (need (r i)) := by
  classical
  have maps : Set.MapsTo Sigma.fst (↑S : Set (Ticket r)) (↑(univ : Finset (Fin 4))) :=
    fun t _ => mem_univ t.1
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_le_sum
  intro i _
  unfold ask
  by_cases h : i ∈ S.image Sigma.fst
  · rw [ite_eq_left (decide_eq_true h)]
    let f : Fin (need (r i)) → Ticket r := fun j => ⟨i,j⟩
    have sub : S.filter (fun t => t.1 = i) ⊆ univ.image f := by
      rintro ⟨k,j⟩ hj
      have e : k = i := (mem_filter.mp hj).2
      subst k
      exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  · have emp : S.filter (fun t => t.1 = i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact h (mem_image.mpr ⟨t,mem_filter.mp ht⟩)
    simp [emp]

theorem chooseTogether (r : Fin 4 → Fin 5) (O : Fin 4 → Finset X)
    (ab : r 1 ≤ r 0) (bc : r 2 ≤ r 1) (cd : r 3 ≤ r 2)
    (many : 8 ≤ (r 0).val+(r 1).val+(r 2).val+(r 3).val)
    (budget : need (r 0)+need (r 1)+need (r 2)+need (r 3) ≤ 8)
    (ha : lo (r 0) ≤ (O 0).card) (hb : lo (r 1) ≤ (O 1).card)
    (hc : boost (r 2) (r 3) ≤ (O 2).card) (hd : boost (r 3) (r 2) ≤ (O 3).card)
    (joint : bonus (r 2) (r 3) ≤ (O 2 ∪ O 3).card) :
    ∃ f : Ticket r → X, Function.Injective f ∧ ∀ t, f t ∈ O t.1 := by
  classical
  let opts : Ticket r → Finset X := fun t => O t.1
  apply (all_card_le_biUnion_card_iff_existsInjective' opts).mp
  intro S
  let seen (i : Fin 4) := decide (i ∈ S.image Sigma.fst)
  let W := S.biUnion opts
  have sub (i : Fin 4) (h : seen i = true) : O i ⊆ W := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (of_decide_eq_true h)
    exact subset_biUnion_of_mem opts ht
  have one (i : Fin 4) {n : ℕ} (h : n ≤ (O i).card) : ask (seen i) n ≤ W.card := by
    unfold ask
    split
    · exact h.trans (card_le_card (sub i ‹_›))
    · exact Nat.zero_le _
  have both : ask (seen 2 && seen 3) (bonus (r 2) (r 3)) ≤ W.card := by
    unfold ask
    split
    · rename_i h
      obtain ⟨h2,h3⟩ := Bool.and_eq_true _ _ |>.mp h
      exact joint.trans (card_le_card (union_subset (sub 2 h2) (sub 3 h3)))
    · exact Nat.zero_le _
  have upper := ticketBound r S
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← Nat.add_assoc] at upper
  exact upper.trans ((hall4 _ _ _ _ ab bc cd many budget (seen 0) (seen 1) (seen 2) (seen 3)).trans
    (max_le (max_le (one 0 ha) (one 1 hb)) (max_le (max_le (one 2 hc) (one 3 hd)) both)))
end EFL13M33Three.QuadNine
