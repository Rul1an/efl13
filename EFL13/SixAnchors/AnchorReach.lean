module
public import EFL13.Outer.OuterCore
@[expose] public section

namespace EFLOuter
open Finset EFL13Geometry

/-- A verified augmentation table for k anchors of size d also normalizes the anchors
inside an arbitrary larger family, regardless of the other line lengths. -/
theorem reach_selected_anchors {Q : Family} {k d : Nat} (lin : Linear Q)
    (hd : 3 ≤ d) (enough : k ≤ count Q d) (T : Nat → Tab)
    (root : Tab.Mem 0 (T 0))
    (levels : ∀ i < k, (T i).all (parentOK (T (i+1)) d) = true) :
    ∃ c, Tab.Mem c (T k) ∧ ∃ τ : Fin 13 ↪ Fin 13,
      (unpack 16 c).toFinset ⊆ Q.image (fun L => mask (L.map τ)) := by
  obtain ⟨A, sub, card⟩ := exists_subset_card_eq (s := Q.filter (fun L => L.card = d)) enough
  have inside : A ⊆ Q := sub.trans (filter_subset _ _)
  have size {L} (h : L ∈ A) := (mem_filter.mp (sub h)).2
  have aLin : Linear A := fun _ h _ j => lin _ (inside h) _ (inside j)
  let lens := List.replicate k d
  have counts (l : Nat) (_ : 3 ≤ l) : count A l = lens.count l := by
    by_cases e : l = d
    · subst l
      rw [count, filter_true_of_mem (fun L h => size h), card]
      simp [lens]
    · have h : A.filter (fun L => L.card = l) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro L h
        obtain ⟨hm,hl⟩ := mem_filter.mp h
        exact e (hl.symm.trans (size hm))
      simp [count, h, lens, List.count_replicate, Ne.symm e]
  have ok (i : Nat) (h : i < lens.length) :
      (T i).all (parentOK (T (i+1)) lens[i]) = true := by
    simpa [lens] using levels i (by simpa [lens] using h)
  obtain ⟨c, mem, τ, D, subA, img, _⟩ := reach T aLin counts
    (by intro l hl; have := List.eq_of_mem_replicate hl; omega) root ok k (by simp [lens])
  exact ⟨c, mem, τ, img ▸ image_subset_image ((subA.trans inside))⟩

end EFLOuter
