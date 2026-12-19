module
public import EFL13.M33Three.CriticalSix
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q S R : Family} {T : Line}

theorem tri_sub (sub : S ⊆ tri Q) : tri S = S :=
  filter_eq_self.mpr fun _ h => (mem_filter.mp (sub h)).2

theorem touch_score (lin : Linear Q) (sub : S ⊆ tri Q) (st : T ∈ S) :
    (touch S T).card + 3 = ∑ p ∈ T, degree S p := by
  have ts := tri_sub sub
  have ls : Linear S := fun A ha B hb => lin A (mem_filter.mp (sub ha)).1 B (mem_filter.mp (sub hb)).1
  have eq := hits_exact ls (show T ∈ tri S from ts.symm ▸ st)
  change _ + _ = (tri S).card + 2 at eq
  have part := card_sdiff_of_subset (show away S T ⊆ tri S from filter_subset _ _)
  have incl : away S T ⊆ tri S := filter_subset _ _
  have bound := card_le_card incl
  have nearT : tri S \ away S T = insert T (touch S T) := by
    ext A
    change A ∈ near S T ↔ _
    rw [near_iff,ts,mem_insert,touch,mem_filter,mem_erase]
    by_cases h : A = T
    · subst A
      have pos : (T ∩ T).Nonempty := card_pos.mp (by rw [inter_self,(mem_filter.mp (sub st)).2]; decide)
      exact iff_of_true ⟨st,pos⟩ (.inl rfl)
    tauto
  rw [nearT,card_insert_of_notMem (by simp [touch])] at part
  omega

theorem touch_mono (sub : R ⊆ S) (T : Line) : touch R T ⊆ touch S T :=
  filter_subset_filter _ (erase_subset_erase T sub)

theorem disjoint_pair (bound : 9 ≤ S.card)
    (reg : ∀ A ∈ S, (touch S A).card = 6) :
    ∃ X ∈ S, ∃ Y ∈ S, (X ∩ Y).card = 0 := by
  obtain ⟨X,sx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨Y,sy,out⟩ := exists_mem_notMem_of_card_lt_card
     (show (insert X (touch S X)).card < S.card by
       rw [card_insert_of_notMem (by simp [touch]),reg X sx]; omega)
  refine ⟨X,sx,Y,sy,?_⟩
  by_contra! h
  have ne : Y ≠ X := fun e => out (mem_insert.mpr (.inl e))
  exact out (mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,sy⟩,card_pos.mp (by omega)⟩)))

theorem SixCore.strict (lin : Linear Q) (sub : S ⊆ tri Q) (crit : Critical S)
    (lo : 9 ≤ S.card) (hi : S.card ≤ 12) :
    9 * S.card < ∑ p : Fin 13, degree S p * degree S p := by
  have score (A) (sa : A ∈ S) : 9 ≤ ∑ p ∈ A, degree S p := by
    rw [← touch_score lin sub sa]
    have := crit.large A sa
    omega
  by_contra! small
  rw [← all_scores,tri_sub sub] at small
  have reg (A) (sa : A ∈ S) : (touch S A).card = 6 := by
    have := crit.large A sa
    by_contra! h
    have strict := sum_lt_sum score ⟨A,sa,by rw [← touch_score lin sub sa]; omega⟩
    rw [sum_const,smul_eq_mul] at strict
    omega
  obtain ⟨X,sx,Y,sy,dis⟩ := disjoint_pair lo reg
  have ne : X ≠ Y := by
    intro e
    rw [e,inter_self,(mem_filter.mp (sub sy)).2] at dis
    contradiction
  have stuck : Stuck S := by
    by_contra no
    apply crit.1
    simpa only [tri_sub sub] using unstuck no
  unfold Stuck at stuck
  rw [tri_sub sub] at stuck
  obtain ⟨R,rs,rx,ry,⟨T,rt,tx,ty⟩,cost⟩ := stuck X sx Y sy dis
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
end EFL13M33Three.Outside.Regular
