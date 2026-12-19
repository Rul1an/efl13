module
public import EFL13.SkLemmaA
public import Mathlib.Data.Finset.Powerset
@[expose] public section

/-! Geometry of two fives and four quads on thirteen points (LEMMA.md, section 3, step 1):
the fives meet, and two quads with exactly two outer points share an outer point. -/
namespace EFLSK
open Finset EFLF3

/-- A labelling that sends each point of `T` into `X`, with `|X| ≤ |T|`, carries `X` onto `T`. -/
theorem image_eq_of_labelling {g : Fin 13 → Fin 13} (bij : Function.Bijective g)
    {T X : Finset (Fin 13)} (sub : ∀ s ∈ T, g s ∈ X) (card : X.card ≤ T.card) :
    X.image (Equiv.ofBijective g bij).symm = T := by
  have eq : T.image g = X := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
      exact sub s hs
    · rw [card_image_of_injective _ bij.1]
      exact card
  rw [← eq, image_image]
  have id : (Equiv.ofBijective g bij).symm ∘ g = id := by
    funext s
    exact Equiv.ofBijective_symm_apply_apply g bij s
  rw [id, image_id]

section Fives
variable {A B : Finset (Fin 13)} {P : Fam}
  (lin : ∀ K ∈ P, ∀ K' ∈ P, K ≠ K' → (K ∩ K').card ≤ 1)
  (shape : ∀ K ∈ P, K.card = 4 ∧ (K ∩ A).card ≤ 1 ∧ (K ∩ B).card ≤ 1)

theorem split_three (K : Finset (Fin 13)) : K ⊆ (K ∩ A) ∪ (K ∩ B) ∪ (K \ (A ∪ B)) := by
  intro x hx
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [hx, ha, hb]

include shape in
/-- A quad meeting both fives at most once has at least two outer points. -/
theorem outer_two {K : Finset (Fin 13)} (hK : K ∈ P) : 2 ≤ (K \ (A ∪ B)).card := by
  obtain ⟨cK, ka, kb⟩ := shape K hK
  have := card_le_card (split_three (A := A) (B := B) K)
  have := card_union_le ((K ∩ A) ∪ (K ∩ B)) (K \ (A ∪ B))
  have := card_union_le (K ∩ A) (K ∩ B)
  omega

theorem outer_sub (A B K : Finset (Fin 13)) : K \ (A ∪ B) ⊆ (A ∪ B)ᶜ :=
  fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2

include lin in
theorem outer_meet {K K' : Finset (Fin 13)} (hK : K ∈ P) (hK' : K' ∈ P) (ne : K ≠ K') :
    ((K \ (A ∪ B)) ∩ (K' \ (A ∪ B))).card ≤ 1 :=
  (card_le_card (inter_subset_inter sdiff_subset sdiff_subset)).trans (lin K hK K' hK' ne)

include lin shape in
/-- Two fives with at least four quads meet (Codex, `VOLGENDE-TRANCHE.md`): with disjoint fives the
three outer points carry only three pairs, and each quad needs its own. -/
theorem fives_meet (cA : A.card = 5) (cB : B.card = 5) (hP : 4 ≤ P.card) : (A ∩ B).Nonempty := by
  by_contra h
  have h0 : (A ∩ B).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
  have cO : ((A ∪ B)ᶜ).card = 3 := by
    rw [card_compl, Fintype.card_fin]
    have := card_union_add_card_inter A B
    omega
  have exact2 : ∀ K ∈ P, (K \ (A ∪ B)).card = 2 := by
    intro K hK
    obtain ⟨K', hK', ne⟩ := exists_mem_ne (show 1 < P.card by omega) K
    have := card_union_add_card_inter (K \ (A ∪ B)) (K' \ (A ∪ B))
    have := card_le_card (union_subset (outer_sub A B K) (outer_sub A B K'))
    have := outer_two shape hK
    have := outer_two shape hK'
    have := outer_meet (A := A) (B := B) lin hK hK' ne.symm
    omega
  have inj : Set.InjOn (fun K => K \ (A ∪ B)) P := by
    intro K hK K' hK' eq
    by_contra ne
    have := outer_meet (A := A) (B := B) lin hK hK' ne
    simp only at eq
    rw [eq, inter_self, exact2 K' hK'] at this
    omega
  have sub : P.image (fun K => K \ (A ∪ B)) ⊆ ((A ∪ B)ᶜ).powersetCard 2 := by
    intro X hX
    obtain ⟨K, hK, rfl⟩ := mem_image.mp hX
    exact mem_powersetCard.mpr ⟨outer_sub A B K, exact2 K hK⟩
  have := card_le_card sub
  rw [card_image_of_injOn inj, card_powersetCard, cO] at this
  have c32 : Nat.choose 3 2 = 3 := rfl
  omega

include lin shape in
/-- With meeting fives and at least three quads, two quads with exactly two outer points share
an outer point: at most one quad has three or more outer points, three disjoint outer pairs do
not fit, and next to a quad with three outer points only one disjoint outer pair fits. -/
theorem adjacent_quads (cA : A.card = 5) (cB : B.card = 5) (one : (A ∩ B).card = 1) (hP : 3 ≤ P.card) :
    ∃ K ∈ P, ∃ K' ∈ P, K ≠ K' ∧ (K \ (A ∪ B)).card = 2 ∧ (K' \ (A ∪ B)).card = 2 ∧
      ((K \ (A ∪ B)) ∩ (K' \ (A ∪ B))).Nonempty := by
  have cO : ((A ∪ B)ᶜ).card = 4 := by
    rw [card_compl, Fintype.card_fin]
    have := card_union_add_card_inter A B
    omega
  by_contra! h
  have small2 : 2 * (P.filter (fun K => (K \ (A ∪ B)).card = 2)).card ≤ 4 := by
    have := pieces (P.filter (fun K => (K \ (A ∪ B)).card = 2)) (fun K => K \ (A ∪ B)) ((A ∪ B)ᶜ)
      (fun K _ => outer_sub A B K) (by
      intro K hK K' hK' ne
      obtain ⟨kp, k2⟩ := mem_filter.mp hK
      obtain ⟨kp', k2'⟩ := mem_filter.mp hK'
      exact disjoint_iff_inter_eq_empty.mpr (h K kp K' kp' ne k2 k2'))
    rw [sum_const_nat (fun K hK => (mem_filter.mp hK).2)] at this
    omega
  have big1 : (P.filter (fun K => ¬(K \ (A ∪ B)).card = 2)).card ≤ 1 := by
    apply card_le_one.mpr
    intro K hK K' hK'
    by_contra ne
    obtain ⟨kp, k2⟩ := mem_filter.mp hK
    obtain ⟨kp', k2'⟩ := mem_filter.mp hK'
    have := outer_two shape kp
    have := outer_two shape kp'
    have := card_union_add_card_inter (K \ (A ∪ B)) (K' \ (A ∪ B))
    have := card_le_card (union_subset (outer_sub A B K) (outer_sub A B K'))
    have := outer_meet (A := A) (B := B) lin kp kp' ne
    omega
  have total : (P.filter (fun K => (K \ (A ∪ B)).card = 2)).card +
      (P.filter (fun K => ¬(K \ (A ∪ B)).card = 2)).card = P.card := card_filter_add_card_filter_not _
  by_cases hbig : (P.filter (fun K => ¬(K \ (A ∪ B)).card = 2)).Nonempty
  · obtain ⟨K0, hK0⟩ := hbig
    obtain ⟨k0p, k0⟩ := mem_filter.mp hK0
    have big0 : 3 ≤ (K0 \ (A ∪ B)).card := by have := outer_two shape k0p; omega
    have rest : (((A ∪ B)ᶜ) \ (K0 \ (A ∪ B))).card ≤ 1 := by
      have := card_sdiff_add_card_inter ((A ∪ B)ᶜ) (K0 \ (A ∪ B))
      rw [inter_eq_right.mpr (outer_sub A B K0)] at this
      omega
    have p := pieces (P.filter (fun K => (K \ (A ∪ B)).card = 2)) (fun K => (K \ (A ∪ B)) \ (K0 \ (A ∪ B)))
      (((A ∪ B)ᶜ) \ (K0 \ (A ∪ B))) (fun K _ => sdiff_subset_sdiff (outer_sub A B K) subset_rfl) (by
        intro K hK K' hK' ne
        obtain ⟨kp, k2⟩ := mem_filter.mp hK
        obtain ⟨kp', k2'⟩ := mem_filter.mp hK'
        exact (disjoint_iff_inter_eq_empty.mpr (h K kp K' kp' ne k2 k2')).mono sdiff_subset sdiff_subset)
    have one' : ∀ K ∈ P.filter (fun K => (K \ (A ∪ B)).card = 2), 1 ≤ ((K \ (A ∪ B)) \ (K0 \ (A ∪ B))).card := by
      intro K hK
      obtain ⟨kp, k2⟩ := mem_filter.mp hK
      have ne : K ≠ K0 := fun e => k0 (by rw [← e]; exact k2)
      have := card_sdiff_add_card_inter (K \ (A ∪ B)) (K0 \ (A ∪ B))
      have := outer_meet (A := A) (B := B) lin kp k0p ne
      omega
    have s := sum_le_sum one'
    rw [← card_eq_sum_ones] at s
    omega
  · rw [not_nonempty_iff_eq_empty.mp hbig, card_empty] at total
    omega

end Fives

/-- A quad meeting each five at most once and with exactly two outer points `o, o'` has
one private point on each five. -/
theorem quad_points {A B K : Finset (Fin 13)} (cK : K.card = 4) (ka : (K ∩ A).card ≤ 1)
    (kb : (K ∩ B).card ≤ 1) (k2 : (K \ (A ∪ B)).card = 2) {o : Fin 13} (ho : o ∈ K \ (A ∪ B)) :
    ∃ a b o', a ∈ A ∧ a ∉ B ∧ b ∈ B ∧ b ∉ A ∧ o' ∉ A ∧ o' ∉ B ∧ o' ≠ o ∧ K = {a, b, o, o'} := by
  have := card_le_card (split_three (A := A) (B := B) K)
  have := card_union_le ((K ∩ A) ∪ (K ∩ B)) (K \ (A ∪ B))
  have := card_union_add_card_inter (K ∩ A) (K ∩ B)
  obtain ⟨a, ha⟩ := card_eq_one.mp (show (K ∩ A).card = 1 by omega)
  obtain ⟨b, hb⟩ := card_eq_one.mp (show (K ∩ B).card = 1 by omega)
  obtain ⟨o', ho'⟩ := card_eq_one.mp
    (show ((K \ (A ∪ B)).erase o).card = 1 by rw [card_erase_of_mem ho, k2])
  have aK := mem_inter.mp (ha ▸ mem_singleton_self a)
  have bK := mem_inter.mp (hb ▸ mem_singleton_self b)
  have o'm : o' ∈ (K \ (A ∪ B)).erase o := ho' ▸ mem_singleton_self o'
  have o'K := mem_sdiff.mp (mem_of_mem_erase o'm)
  have none : ∀ x, x ∈ K ∩ A → x ∈ K ∩ B → False := fun x h h' => by
    have : x ∈ (K ∩ A) ∩ (K ∩ B) := mem_inter.mpr ⟨h, h'⟩
    rw [card_eq_zero.mp (show ((K ∩ A) ∩ (K ∩ B)).card = 0 by omega)] at this
    exact notMem_empty x this
  refine ⟨a, b, o', aK.2, fun h => none a (mem_inter.mpr aK) (mem_inter.mpr ⟨aK.1, h⟩), bK.2,
    fun h => none b (mem_inter.mpr ⟨bK.1, h⟩) (mem_inter.mpr bK),
    fun h => o'K.2 (mem_union_left _ h), fun h => o'K.2 (mem_union_right _ h), ne_of_mem_erase o'm, ?_⟩
  have outer : K \ (A ∪ B) = {o, o'} := by rw [← insert_erase ho, ho']
  refine eq_of_subset_of_card_le (fun x hx => ?_) (cK ▸ card_le_four)
  rcases mem_union.mp (split_three (A := A) (B := B) K hx) with h | h
  · rcases mem_union.mp h with h | h
    · rw [ha, mem_singleton] at h
      simp [h]
    · rw [hb, mem_singleton] at h
      simp [h]
  · rw [outer] at h
    rcases mem_insert.mp h with h | h
    · simp [h]
    · simp [mem_singleton.mp h]

end EFLSK

