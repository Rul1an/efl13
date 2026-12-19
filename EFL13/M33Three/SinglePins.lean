module
public import EFL13.M33Three.GridBoundEnd
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Single
open EFL13Geometry EFL13Completion Finset
variable {Q K S R : Family} {h k x y : Fin 13} {X Y T : Line}
theorem pins_work (hi : S.card ≤ 12) (reg : ∀ A ∈ S, (touch S A).card = 6)
    (sx : X ∈ S) (sy : Y ∈ S) (ne : X ≠ Y) (dis : (X ∩ Y).card = 0)
    (rs : R ⊆ S) (rx : X ∈ R) (ry : Y ∈ R)
    (rt : T ∈ R) (tx : T ≠ X) (ty : T ≠ Y)
    (cost : ∀ A ∈ R, A ≠ X → A ≠ Y → 6 ≤ Cost R X Y A) : False := by
  have closed (A) (ra : A ∈ R) (ax : A ≠ X) (ay : A ≠ Y) :
      touch R A = touch S A ∧ ¬ (X ∈ touch R A ∧ Y ∈ touch R A) := by
    have large := cost A ra ax ay
    unfold Cost at large
    have up := card_le_card (touch_mono rs A)
    rw [reg A (rs ra)] at up
    split at large
    · omega
    · next no => exact ⟨eq_of_subset_of_card_le (touch_mono rs A) (by rw [reg A (rs ra)]; omega),no⟩
  have eight : 8 ≤ R.card := by
    obtain ⟨same,miss⟩ := closed T rt tx ty
    have incl : touch R T ⊆ R.erase T := filter_subset _ _
    have lt : (touch R T).card < (R.erase T).card := by
      by_contra! rev
      rw [eq_of_subset_of_card_le incl rev] at miss
      exact miss ⟨mem_erase.mpr ⟨tx.symm,rx⟩,mem_erase.mpr ⟨ty.symm,ry⟩⟩
    rw [same,reg T (rs rt),card_erase_of_mem rt] at lt
    omega
  have equal : R = S := by
    apply eq_of_subset_of_card_le rs
    by_contra! less
    obtain ⟨B,sb,br⟩ := exists_mem_notMem_of_card_lt_card less
    have incl : insert B (touch S B) ⊆ insert X (insert Y (S \ R)) := by
      intro A ha
      rcases mem_insert.mp ha with rfl|a
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨sb,br⟩))
      obtain ⟨ab,hit⟩ := mem_filter.mp a
      obtain ⟨ne,sa⟩ := mem_erase.mp ab
      simp only [mem_insert,mem_sdiff]
      by_cases ax : A = X
      · exact .inl ax
      by_cases ay : A = Y
      · exact .inr (.inl ay)
      refine .inr (.inr ⟨sa,fun ra => ?_⟩)
      have ba : B ∈ touch S A := mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm,sb⟩,by rwa [inter_comm]⟩
      rw [← (closed A ra ax ay).1] at ba
      exact br (mem_erase.mp (mem_filter.mp ba).1).2
    have size := (card_le_card incl).trans (card_insert_le _ _)
    rw [card_insert_of_notMem (by simp [touch]),reg B sb] at size
    have u := card_insert_le Y (S \ R)
    rw [card_sdiff_of_subset rs] at u
    omega
  subst R
  have incl : insert X (touch S X) ∪ insert Y (touch S Y) ⊆ S :=
    union_subset (insert_subset sx ((filter_subset _ _).trans (erase_subset X S)))
      (insert_subset sy ((filter_subset _ _).trans (erase_subset Y S)))
  have split : Disjoint (insert X (touch S X)) (insert Y (touch S Y)) := by
    refine disjoint_left.mpr ?_
    intro A a b
    rcases mem_insert.mp a with rfl|a
    · rcases mem_insert.mp b with h|h
      · exact ne h
      · have := card_pos.mpr (mem_filter.mp h).2
        rw [inter_comm] at this
        omega
    rcases mem_insert.mp b with rfl|b
    · have := card_pos.mpr (mem_filter.mp a).2
      omega
    obtain ⟨ax,hx⟩ := mem_filter.mp a
    obtain ⟨ay,hy⟩ := mem_filter.mp b
    obtain ⟨an,sa⟩ := mem_erase.mp ax
    have bn := (mem_erase.mp ay).1
    exact (closed A sa an bn).2 ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨an.symm,sx⟩,by rwa [inter_comm]⟩,
      mem_filter.mpr ⟨mem_erase.mpr ⟨bn.symm,sy⟩,by rwa [inter_comm]⟩⟩
  have size := card_le_card incl
  rw [card_union_of_disjoint split,card_insert_of_notMem (by simp [touch]),
    card_insert_of_notMem (by simp [touch]),reg X sx,reg Y sy] at size
  omega
end EFL13M33Three.Outside.Regular.Single
