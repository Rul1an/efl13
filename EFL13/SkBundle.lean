module
public import EFL13.SkBundleDef
@[expose] public section

/-! Lemma A′: a checked bundle certificate makes every linear family with that skeleton
12-degenerate, for every number of triples. -/
namespace EFLSK
open Finset EFLF3

section Family
variable {b : BCert} {Q : Fam}
  (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
  (hK : Q.filter (fun L => 4 ≤ L.card) = b.c.lines)
  (size : ∀ L ∈ Q, 2 ≤ L.card)
include linear hK size

omit linear size in
theorem not_long_of_z (hb : b.Check) {M : Finset (Fin 13)} (hm : M ∈ Q) (hz : b.z ∈ M) : M.card ≤ 3 := by
  by_contra h
  obtain ⟨m, hm', rfl⟩ := mem_lines.mp (hK ▸ mem_filter.mpr ⟨hm, by omega⟩ : M ∈ b.c.lines)
  have := hb.1 m hm'
  rw [mem_maskSet] at hz
  simp_all

/-- Phase 3: the pair line `{z, w}` sees the skeleton lines through `w` and the lines through
`z` that are still present, weighted by the bundle order. -/
theorem bundle_pair (hb : b.Check) {w : Fin 13} (wz : w ≠ b.z) (hl : {b.z, w} ∈ Q) :
    (Q.filter (fun M => M ≠ {b.z, w} ∧ ({b.z, w} ∩ M).Nonempty ∧ b.rank {b.z, w} ≤ b.rank M)).card ≤ 12 := by
  set e : Finset (Fin 13) := {b.z, w}
  have re : b.rank e = b.c.order.length + 2 + b.zidx w := b.rank_zpair wz
  have sub : Q.filter (fun M => M ≠ e ∧ (e ∩ M).Nonempty ∧ b.rank e ≤ b.rank M) ⊆
      b.c.lines.filter (fun M => w ∈ M) ∪
      (Q.filter (fun M => b.z ∈ M ∧ M.card ≤ 3 ∧ (M = e ∨ b.rank e ≤ b.rank M))).erase e := by
    intro M hm
    obtain ⟨mq, mne, ⟨v, hv⟩, r⟩ := mem_filter.mp hm
    obtain ⟨ve, vm⟩ := mem_inter.mp hv
    rcases mem_insert.mp ve with rfl | vw
    · exact mem_union_right _ (mem_erase.mpr ⟨mne, mem_filter.mpr ⟨mq, vm,
        not_long_of_z hK hb mq vm, Or.inr r⟩⟩)
    · rw [mem_singleton.mp vw] at vm
      apply mem_union_left
      refine mem_filter.mpr ⟨hK ▸ mem_filter.mpr ⟨mq, ?_⟩, vm⟩
      by_contra small
      have zM : b.z ∉ M := fun zm => by
        have := two_le_inter wz.symm zm vm (show b.z ∈ e from mem_insert_self _ _)
          (show w ∈ e from mem_insert_of_mem (mem_singleton_self _))
        have := linear M mq e hl mne
        omega
      have := size M mq
      rcases (show M.card = 2 ∨ M.card = 3 by omega) with h | h
      · rw [b.rank_short (by omega) zM] at r
        have := rank_small b.c (show M.card < 3 by omega)
        omega
      · rw [b.rank_triple h zM] at r
        omega
  set B := Q.filter (fun M => b.z ∈ M ∧ M.card ≤ 3 ∧ (M = e ∨ b.rank e ≤ b.rank M))
  have eB : e ∈ B := mem_filter.mpr ⟨hl, mem_insert_self _ _, by rw [card_pair wz.symm]; omega, Or.inl rfl⟩
  have each : ∀ N ∈ B, 2 ≤ ((N.erase b.z) ∩ b.late w).card + ((N.erase b.z) ∩ b.late w).card +
      ((N.erase b.z) ∩ b.soon w).card := by
    intro N hn
    obtain ⟨nq, zn, small, r⟩ := mem_filter.mp hn
    have split : N.erase b.z ⊆ ((N.erase b.z) ∩ b.late w) ∪ ((N.erase b.z) ∩ b.soon w) := by
      intro v hv
      have vz := ne_of_mem_erase hv
      rcases le_or_gt (b.zidx w) (b.zidx v) with h | h
      · exact mem_union_left _ (mem_inter.mpr ⟨hv, mem_filter.mpr ⟨mem_univ _, vz, h⟩⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_filter.mpr ⟨mem_univ _, vz, h⟩⟩)
    have h1 := card_le_card split
    have h2 := card_union_le ((N.erase b.z) ∩ b.late w) ((N.erase b.z) ∩ b.soon w)
    rw [card_erase_of_mem zn] at h1
    have := size N nq
    rcases (show N.card = 2 ∨ N.card = 3 by omega) with two | three
    · obtain ⟨v, hv⟩ := card_eq_one.mp (show (N.erase b.z).card = 1 by rw [card_erase_of_mem zn, two])
      have vm : v ∈ N.erase b.z := hv ▸ mem_singleton_self v
      have vz := ne_of_mem_erase vm
      have eq : N = {b.z, v} := by
        rw [← insert_erase zn, hv]
      have late : v ∈ b.late w := by
        refine mem_filter.mpr ⟨mem_univ _, vz, ?_⟩
        rcases r with h | h
        · rw [h] at eq
          have : v ∈ ({b.z, w} : Finset (Fin 13)) := by
            rw [show ({b.z, w} : Finset (Fin 13)) = e from rfl, eq]
            exact mem_insert_of_mem (mem_singleton_self v)
          rcases mem_insert.mp this with h' | h'
          · exact absurd h' vz
          · rw [mem_singleton.mp h']
        · rw [eq, b.rank_zpair vz, re] at h
          omega
      have := card_pos.mpr ⟨v, mem_inter.mpr ⟨vm, late⟩⟩
      omega
    · omega
  have disj : ∀ N ∈ B, ∀ N' ∈ B, N ≠ N' → Disjoint (N.erase b.z) (N'.erase b.z) := by
    intro N hn N' hn' ne
    refine disjoint_left.mpr (fun v hv hv' => ?_)
    have two := two_le_inter (ne_of_mem_erase hv).symm (mem_filter.mp hn).2.1 (mem_of_mem_erase hv)
      (mem_filter.mp hn').2.1 (mem_of_mem_erase hv')
    have := linear N (mem_filter.mp hn).1 N' (mem_filter.mp hn').1 ne
    omega
  have d1 := pieces B (fun N => (N.erase b.z) ∩ b.late w) (b.late w) (fun _ _ => inter_subset_right)
    (fun N hn N' hn' ne => (disj N hn N' hn' ne).mono inter_subset_left inter_subset_left)
  have d2 := pieces B (fun N => (N.erase b.z) ∩ b.soon w) (b.soon w) (fun _ _ => inter_subset_right)
    (fun N hn N' hn' ne => (disj N hn N' hn' ne).mono inter_subset_left inter_subset_left)
  have s := sum_le_sum each
  rw [sum_add_distrib, sum_add_distrib] at s
  have two : (∑ _N ∈ B, 2) = 2 * B.card := by simp [mul_comm]
  rw [two] at s
  have kw := k_spec b.c w
  have := card_le_card sub
  have := card_union_le (b.c.lines.filter (fun M => w ∈ M)) (B.erase e)
  have := card_erase_add_one eB
  have := hb.2.2.2.2.1 w wz
  omega

omit size in
/-- Phase 4: the skeleton and the triples through `z` come last. -/
theorem bundle_top (hb : b.Check) {L : Finset (Fin 13)} (hl : L ∈ Q)
    (top : 4 ≤ L.card ∨ (L.card = 3 ∧ b.z ∈ L)) :
    (Q.filter (fun M => M ≠ L ∧ (L ∩ M).Nonempty ∧ b.rank L ≤ b.rank M)).card ≤ 12 := by
  set Zt := Q.filter (fun M => M.card = 3 ∧ b.z ∈ M)
  have sub : Q.filter (fun M => M ≠ L ∧ (L ∩ M).Nonempty ∧ b.rank L ≤ b.rank M) ⊆ (b.c.lines ∪ Zt).erase L := by
    intro M hm
    obtain ⟨mq, ne, _, r⟩ := mem_filter.mp hm
    rw [b.rank_top top] at r
    by_cases mt : 4 ≤ M.card ∨ (M.card = 3 ∧ b.z ∈ M)
    · rcases mt with h | h
      · exact mem_erase.mpr ⟨ne, mem_union_left _ (hK ▸ mem_filter.mpr ⟨mq, h⟩)⟩
      · exact mem_erase.mpr ⟨ne, mem_union_right _ (mem_filter.mpr ⟨mq, h⟩)⟩
    · have := b.rank_lt_top mt
      omega
  have lin : L ∈ b.c.lines ∪ Zt := by
    rcases top with h | h
    · exact mem_union_left _ (hK ▸ mem_filter.mpr ⟨hl, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hl, h⟩)
  have zt : 2 * Zt.card ≤ b.vz.card := by
    have p := pieces Zt (fun M => M.erase b.z) b.vz (by
      intro M hm v hv
      obtain ⟨mq, c3, zm⟩ := mem_filter.mp hm
      obtain ⟨u, hu⟩ := card_pos.mp (show 0 < ((M.erase b.z).erase v).card by
        rw [card_erase_of_mem hv, card_erase_of_mem zm, c3]; omega)
      have um := mem_of_mem_erase (mem_of_mem_erase hu)
      refine mem_filter.mpr ⟨mem_univ _, ne_of_mem_erase hv, u, ne_of_mem_erase (mem_of_mem_erase hu),
        resid_of_mem linear hK mq (by omega) (mem_of_mem_erase hv) um (ne_of_mem_erase hu).symm⟩) (by
      intro M hm M' hm' ne
      refine disjoint_left.mpr (fun v hv hv' => ?_)
      have two := two_le_inter (ne_of_mem_erase hv).symm (mem_filter.mp hm).2.2 (mem_of_mem_erase hv)
        (mem_filter.mp hm').2.2 (mem_of_mem_erase hv')
      have := linear M (mem_filter.mp hm).1 M' (mem_filter.mp hm').1 ne
      omega)
    rw [sum_congr rfl (fun M hm => by
      rw [card_erase_of_mem (mem_filter.mp hm).2.2, (mem_filter.mp hm).2.1]), sum_const_nat (fun _ _ => rfl)] at p
    omega
  have := card_le_card sub
  have := card_erase_of_mem lin
  have := card_union_le b.c.lines Zt
  have := hb.2.2.2.2.2
  omega

end Family

/-- Lemma A′, degenerate form: every number of triples. -/
theorem bundle_certificate_degenerate (b : BCert) (hb : b.Check) (Q : Finset (Finset (Fin 13)))
    (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (hK : Q.filter (fun L => 4 ≤ L.card) = b.c.lines) : Degenerate 12 Q := by
  apply degenerate_of_rank b.rank
  intro L hl
  by_cases top : 4 ≤ L.card ∨ (L.card = 3 ∧ b.z ∈ L)
  · exact bundle_top linear hK hb hl top
  have l4 : ¬4 ≤ L.card := fun h => top (Or.inl h)
  have := size L hl
  by_cases three : L.card = 3
  · have zL : b.z ∉ L := fun h => top (Or.inr ⟨three, h⟩)
    rw [b.rank_triple three zL]
    apply triple_phase linear hK size hl three {b.z}
    · intro p hp N nq prN pn two v hv
      have zN : b.z ∈ N := by
        by_contra zN
        rw [b.rank_short (by omega) zN] at prN
        have := rank_small b.c (show N.card < 3 by omega)
        omega
      have pz : p ≠ b.z := fun h => zL (h ▸ hp)
      have zm : b.z ∈ N.erase p := mem_erase.mpr ⟨pz.symm, zN⟩
      exact mem_singleton.mpr (card_le_one.mp (by rw [card_erase_of_mem pn, two]) v hv b.z zm)
    · intro a d e hM ad ae de
      have m := fun u v (hu : u ∈ ({a, d, e} : Finset (Fin 13))) (hv : v ∈ ({a, d, e} : Finset (Fin 13)))
        (ne : u ≠ v) => resid_of_mem linear hK hl (by omega) (hM ▸ hu) (hM ▸ hv) ne
      have nz := fun u (hu : u ∈ ({a, d, e} : Finset (Fin 13))) (h : u = b.z) => zL (h ▸ hM ▸ hu)
      have := hb.2.2.2.1 a d e (m a d (by simp) (by simp) ad) (m a e (by simp) (by simp) ae)
        (m d e (by simp) (by simp) de) (nz a (by simp)) (nz d (by simp)) (nz e (by simp))
      simpa [Cert.TriOK] using this
  have two : L.card = 2 := by omega
  obtain ⟨x, u, ne, rfl⟩ := card_eq_two.mp two
  by_cases zL : b.z ∈ ({x, u} : Finset (Fin 13))
  · rcases mem_insert.mp zL with h | h
    · subst h
      exact bundle_pair linear hK size hb ne.symm hl
    · have h' := mem_singleton.mp h
      subst h'
      rw [pair_comm] at hl ⊢
      exact bundle_pair linear hK size hb ne hl
  have xz : x ≠ b.z := fun h => zL (h ▸ mem_insert_self _ _)
  have uz : u ≠ b.z := fun h => zL (h ▸ mem_insert_of_mem (mem_singleton_self _))
  have ap := resid_of_mem linear hK hl (by rw [two]; omega) (mem_insert_self x {u})
    (mem_insert_of_mem (mem_singleton_self u)) ne
  apply pair_phase linear hK size b.rank ne hl (hb.2.2.1 x u ap xz uz)
  intro M mq r
  rw [b.rank_short (by omega) zL] at r
  have rs := rank_small b.c (show ({x, u} : Finset (Fin 13)).card < 3 by omega)
  have := size M mq
  by_cases m3 : 3 ≤ M.card
  · rw [rank_big b.c m3]
    omega
  by_cases zM : b.z ∈ M
  · obtain ⟨v, hv⟩ := card_eq_one.mp (show (M.erase b.z).card = 1 by rw [card_erase_of_mem zM]; omega)
    have vm : v ∈ M.erase b.z := hv ▸ mem_singleton_self v
    rw [show M = {b.z, v} by rw [← insert_erase zM, hv], b.crank_zpair hb.2.1 (ne_of_mem_erase vm)]
    omega
  · rwa [b.rank_short (by omega) zM] at r

/-- Lemma A′: thirteen colours for every number of triples. -/
theorem bundle_certificate_sound (b : BCert) (hb : b.Check) (Q : Finset (Finset (Fin 13)))
    (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (hK : Q.filter (fun L => 4 ≤ L.card) = b.c.lines) :
    ∃ col : ↥Q → Fin 13, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → col L ≠ col M :=
  subtype_colour (colour_of_degenerate (bundle_certificate_degenerate b hb Q size linear hK))

end EFLSK

#check @EFLSK.bundle_certificate_sound
#check @EFLSK.bundle_certificate_degenerate
