module
public import EFL13.SkSound
@[expose] public section

/-! Lemma A as a certificate theorem, and its transport along point permutations. -/
namespace EFLSK
open Finset EFLF3

/-- Lemma A, degenerate form: a checked certificate makes every linear family with skeleton
`c.lines` and at most `13 - |K|` triples 12-degenerate. -/
theorem skeleton_certificate_degenerate (c : Cert) (hc : c.Check) (Q : Finset (Finset (Fin 13)))
    (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (hK : Q.filter (fun L => 4 ≤ L.card) = c.lines)
    (top : (Q.filter (fun L => L.card = 3)).card + c.lines.card ≤ 13) : Degenerate 12 Q := by
  apply degenerate_of_rank c.rank
  intro L hl
  by_cases big : 3 ≤ L.card
  · have sub : Q.filter (fun M => M ≠ L ∧ (L ∩ M).Nonempty ∧ c.rank L ≤ c.rank M) ⊆
        (Q.filter (fun M => 3 ≤ M.card)).erase L := by
      intro M hm
      obtain ⟨mq, ne, _, r⟩ := mem_filter.mp hm
      rw [rank_big c big] at r
      have : 3 ≤ M.card := by
        by_contra h
        have := rank_small c (show M.card < 3 by omega)
        omega
      exact mem_erase.mpr ⟨ne, mem_filter.mpr ⟨mq, this⟩⟩
    have e := card_erase_of_mem (show L ∈ Q.filter (fun M => 3 ≤ M.card) from mem_filter.mpr ⟨hl, big⟩)
    have split : Q.filter (fun M => 3 ≤ M.card) ⊆
        Q.filter (fun M => M.card = 3) ∪ Q.filter (fun M => 4 ≤ M.card) := by
      intro M hm
      obtain ⟨mq, h⟩ := mem_filter.mp hm
      rcases (show M.card = 3 ∨ 4 ≤ M.card by omega) with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨mq, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mq, h⟩)
    have := (card_le_card split).trans (card_union_le _ _)
    rw [hK] at this
    have := card_le_card sub
    omega
  · have two : L.card = 2 := by have := size L hl; omega
    obtain ⟨x, u, ne, rfl⟩ := card_eq_two.mp two
    have flip : ({u, x} : Finset (Fin 13)) = {x, u} := pair_comm u x
    have sx := star_bound linear hK size ne hl
    have su := star_bound linear hK size ne.symm (flip ▸ hl)
    rw [flip] at su
    have sub : Q.filter (fun M => M ≠ {x, u} ∧ ({x, u} ∩ M).Nonempty ∧ c.rank {x, u} ≤ c.rank M) ⊆
        Q.filter (fun M => M ≠ {x, u} ∧ x ∈ M ∧ c.rank {x, u} ≤ c.rank M) ∪
        Q.filter (fun M => M ≠ {x, u} ∧ u ∈ M ∧ c.rank {x, u} ≤ c.rank M) := by
      intro M hm
      obtain ⟨mq, mne, ⟨v, hv⟩, r⟩ := mem_filter.mp hm
      obtain ⟨vl, vm⟩ := mem_inter.mp hv
      rcases mem_insert.mp vl with rfl | vu
      · exact mem_union_left _ (mem_filter.mpr ⟨mq, mne, vm, r⟩)
      · rw [mem_singleton.mp vu] at vm
        exact mem_union_right _ (mem_filter.mpr ⟨mq, mne, vm, r⟩)
    have ap := resid_of_mem linear hK hl (by rw [two]; omega) (mem_insert_self x {u})
      (mem_insert_of_mem (mem_singleton_self u)) ne
    have k := hc x u ap
    have := (card_le_card sub).trans (card_union_le _ _)
    omega

/-- Lemma A (Claude, `LEMMA.md`): with a checked certificate, every linear family whose lines
with at least four points are exactly the skeleton, with at most `13 - |K|` triples, has a
proper colouring of its lines with thirteen colours. -/
theorem skeleton_certificate_sound (c : Cert) (hc : c.Check) (Q : Finset (Finset (Fin 13)))
    (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (hK : Q.filter (fun L => 4 ≤ L.card) = c.lines)
    (top : (Q.filter (fun L => L.card = 3)).card + c.lines.card ≤ 13) :
    ∃ col : ↥Q → Fin 13, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → col L ≠ col M :=
  subtype_colour (colour_of_degenerate (skeleton_certificate_degenerate c hc Q size linear hK top))

/-- Filtering by a condition on the size commutes with relabelling the points. -/
theorem filter_card_image (e : Fin 13 ≃ Fin 13) (Q : Fam) (p : ℕ → Prop) [DecidablePred p] :
    (Q.image (·.image e)).filter (fun L => p L.card) = (Q.filter (fun L => p L.card)).image (·.image e) := by
  rw [filter_image]
  congr 1
  ext L
  simp [card_image_of_injective _ e.injective]

/-- Lemma A for every family whose skeleton is carried onto the certificate skeleton by a
permutation of the points. -/
theorem cert_transport (c : Cert) (hc : c.Check) (Q : Fam) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1) (e : Fin 13 ≃ Fin 13)
    (he : (Q.filter (fun L => 4 ≤ L.card)).image (·.image e) = c.lines)
    (top : (Q.filter (fun L => L.card = 3)).card + c.lines.card ≤ 13) : Degenerate 12 Q := by
  have card (L : Finset (Fin 13)) : (L.image e).card = L.card := card_image_of_injective _ e.injective
  apply degenerate_transport e
  apply skeleton_certificate_degenerate c hc
  · intro L' hl'
    obtain ⟨L, hl, rfl⟩ := mem_image.mp hl'
    rw [card]
    exact size L hl
  · intro L' hl' M' hm' ne
    obtain ⟨L, hl, rfl⟩ := mem_image.mp hl'
    obtain ⟨M, hm, rfl⟩ := mem_image.mp hm'
    rw [← image_inter _ _ e.injective, card]
    exact linear L hl M hm (fun eq => ne (congrArg _ eq))
  · rw [filter_card_image e Q (fun n => 4 ≤ n), he]
  · rw [filter_card_image e Q (fun n => n = 3)]
    have := card_image_le (s := Q.filter (fun L => L.card = 3)) (f := (·.image e))
    omega

end EFLSK

#check @EFLSK.skeleton_certificate_sound
#check @EFLSK.skeleton_certificate_degenerate
#check @EFLSK.cert_transport
