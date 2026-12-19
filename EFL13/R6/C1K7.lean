module
public import EFL13.R6.C1D6Four
@[expose] public section

/-!
# Sluiting van c1 voor K₇ (`(D6 F L).card = 7`, voor alle `1 ≤ u ≤ 6`)

Antigravity — Gemini 4 Neon (Extra High), 7 december 2026. Privé.

Zonder enumeratie over ankertoewijzingen bewijzen we rechtstreeks vanuit `LL.Space F`,
`L ∈ F`, `L.card = 6`, `K F L = 0`, `0 < u F L` en `(D6 F L).card = 7` dat `F` 13-kleurbaar is:

* `k7_u6_colorable`: voor `u = 6` (`Anc = ∅`, `m = 64`) is `F` na puntpermutatie gelijk aan de
  canonische 64-lijnenfamilie `{L0} ∪ K₇ ∪ K_{6,7}`, waarvoor de kernel één expliciete 13-kleuring
  via `checksColors`/`colors_sound` en `colorable_of_permFamily` controleert.
* `k7_colorable_of_m0_ge2`: voor `1 ≤ u ≤ 5` volstaat een buitenmatching `M0` van grootte 3
  (of grootte 2 bij `u ≤ 3`) die `Pi F L` dekt.
* `k7_match3_of_deg_ge3`: een 6-punten-deelgraaf van `Out` met minimumgraad ≥ 3 heeft een
  3-matching (direct augmentatiebewijs).
* `c1_colorable_d6_eq7`: dekt `u ∈ {4, 5}`, `|Pi| = 6`, `|Pi| = 5` en `|Pi| ≤ 4` (niet-ster
  `Out` met `|Out| ≥ 6` → altijd een 2-matching die `{x1, x2} ⊇ Pi` dekt).
-/

namespace EFL13C1Census
open Finset LL EFL13C9Census EFL13K0Census

section K7Case
variable {F : Finset Line} {L : Line}

/-! ## Geval `u = 6` (`Anc = ∅`, `m = 64`): canonische 13-kleuring op permutatie na -/

private def k7_u6_rows : List EFL13RankSixCatalogue.Row :=
  [(63, 0), (65, 7), (66, 8), (68, 9), (72, 10), (80, 11), (96, 12), (129, 9),
   (130, 2), (132, 12), (136, 11), (144, 10), (160, 7), (192, 1), (257, 11), (258, 12),
   (260, 7), (264, 4), (272, 8), (288, 9), (320, 2), (384, 3), (513, 10), (514, 11),
   (516, 8), (520, 7), (528, 9), (544, 6), (576, 3), (640, 4), (768, 5), (1025, 1),
   (1026, 9), (1028, 11), (1032, 8), (1040, 12), (1056, 10), (1088, 4), (1152, 5), (1280, 6),
   (1536, 0), (2049, 8), (2050, 10), (2052, 3), (2056, 12), (2064, 7), (2080, 11), (2112, 5),
   (2176, 6), (2304, 0), (2560, 1), (3072, 2), (4097, 12), (4098, 7), (4100, 10), (4104, 9),
   (4112, 5), (4128, 8), (4160, 6), (4224, 0), (4352, 1), (4608, 2), (5120, 3), (6144, 4)]

private theorem k7_u6_colors_ok : EFL13RankSixCatalogue.checksColors k7_u6_rows = true := by
  decide +kernel

private theorem k7_u6_family_eq :
    EFL13RankSixCatalogue.family k7_u6_rows =
      insert (EFL13RankSixCatalogue.line 63)
        (((univ : Finset P).powersetCard 2).filter
          (fun e => ¬ e ⊆ EFL13RankSixCatalogue.line 63)) := by
  decide +kernel

theorem k7_u6_colorable (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hd7 : (D6 F L).card = 7) (hu6 : u F L = 6) :
    EFL13Completion.Colorable F := by
  classical
  have hD6_eq : D6 F L = univ \ L :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_outside_seven h6, hd7])
  obtain ⟨hAnc0, -, hOut⟩ := anc_empty_of_u6 g hL h6 hu6
  -- Elke lijn M ∈ F \ {L} heeft grootte 2 en ligt niet binnen L:
  have hF_eq : F = insert L (((univ : Finset P).powersetCard 2).filter (fun e => ¬ e ⊆ L)) := by
    have hM2 : ∀ M ∈ F, M ≠ L → M.card = 2 ∧ ¬ M ⊆ L := by
      intro M hMF hML
      have hsubL : ¬ M ⊆ L := by
        intro hsub
        have h2 := g.size M hMF
        have hlin := g.linear M hMF L hL hML
        have heq : M ∩ L = M := inter_eq_left.2 hsub
        rw [heq] at hlin
        omega
      refine ⟨?_, hsubL⟩
      by_cases hge2 : 2 ≤ (M \ L).card
      · have hMHp : M ∈ Hp F L := mem_filter.2 ⟨hMF, Or.inr hge2⟩
        have hMO : M ∈ Out F L := hOut M hMHp hML
        obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < (M \ L).card)
        have hxD : x ∈ D6 F L := hD6_eq.symm ▸ mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hx).2⟩
        have h2 := d6_all_pairs g h6 hxD hMHp hML (mem_sdiff.1 hx).1
        rwa [out_sdiff hMO] at h2
      · have hle1L : (M ∩ L).card ≤ 1 := g.linear M hMF L hL hML
        have hsp : (M ∩ L).card + (M \ L).card = M.card := by
          have hun : (M ∩ L) ∪ (M \ L) = M := by
            ext z; simp only [mem_union, mem_inter, mem_sdiff]; by_cases hz : z ∈ L <;> simp [hz]
          have hd : Disjoint (M ∩ L) (M \ L) := by
            rw [disjoint_left]; intro z h1 h2; exact (mem_sdiff.1 h2).2 (mem_inter.1 h1).2
          rw [← card_union_of_disjoint hd, hun]
        have hsz := g.size M hMF
        omega
    ext M
    constructor
    · intro hMF
      by_cases e : M = L
      · rw [e]; exact mem_insert_self _ _
      · obtain ⟨h2, hnsub⟩ := hM2 M hMF e
        exact mem_insert_of_mem (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, h2⟩, hnsub⟩)
    · intro hM
      rcases mem_insert.1 hM with rfl | hM'
      · exact hL
      · obtain ⟨hcard2, hnsub⟩ := mem_filter.1 hM'
        have h2 := (mem_powersetCard.1 hcard2).2
        obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
        obtain ⟨N, hNF, hxN, hyN⟩ := g.complete x y hxy
        have hNL : N ≠ L := fun e => hnsub (by
          intro z hz; rcases mem_insert.1 hz with rfl | hz
          · exact e ▸ hxN
          · rw [mem_singleton.1 hz]; exact e ▸ hyN)
        have hN2 := (hM2 N hNF hNL).1
        have hsub : ({x, y} : Finset P) ⊆ N := by
          intro z hz; rcases mem_insert.1 hz with rfl | hz
          · exact hxN
          · rw [mem_singleton.1 hz]; exact hyN
        have hEq : ({x, y} : Line) = N := eq_of_subset_of_card_le hsub (by rw [hN2, card_pair hxy])
        rwa [hEq]
  -- Bouw een permutatie p : Equiv.Perm P die L op L0 := line 63 afbeeldt!
  let L0 : Line := EFL13RankSixCatalogue.line 63
  have hL06 : L0.card = 6 := by decide +kernel
  have hcardL : Fintype.card ↥L = Fintype.card ↥L0 := by
    rw [Fintype.card_coe, Fintype.card_coe, h6, hL06]
  have hcardX : Fintype.card ↥(univ \ L) = Fintype.card ↥(univ \ L0) := by
    rw [Fintype.card_coe, Fintype.card_coe, card_outside_seven h6, card_outside_seven hL06]
  let eL : ↥L ≃ ↥L0 := Fintype.equivOfCardEq hcardL
  let eX : ↥(univ \ L) ≃ ↥(univ \ L0) := Fintype.equivOfCardEq hcardX
  let f1 : P → P := fun x =>
    if h : x ∈ L then (eL ⟨x, h⟩).val else (eX ⟨x, mem_sdiff.2 ⟨mem_univ _, h⟩⟩).val
  let f2 : P → P := fun y =>
    if h : y ∈ L0 then (eL.symm ⟨y, h⟩).val else (eX.symm ⟨y, mem_sdiff.2 ⟨mem_univ _, h⟩⟩).val
  have hf12 : Function.LeftInverse f2 f1 := by
    intro x
    dsimp [f1, f2]
    by_cases h : x ∈ L
    · rw [dite_eq_left h, dite_eq_left (eL ⟨x, h⟩).property]
      simp
    · have hnot : (eX ⟨x, mem_sdiff.2 ⟨mem_univ _, h⟩⟩).val ∉ L0 :=
        (mem_sdiff.1 (eX ⟨x, mem_sdiff.2 ⟨mem_univ _, h⟩⟩).property).2
      rw [dite_eq_right h, dite_eq_right hnot]
      simp
  have hf21 : Function.RightInverse f2 f1 := by
    intro y
    dsimp [f1, f2]
    by_cases h : y ∈ L0
    · rw [dite_eq_left h, dite_eq_left (eL.symm ⟨y, h⟩).property]
      simp
    · have hnot : (eX.symm ⟨y, mem_sdiff.2 ⟨mem_univ _, h⟩⟩).val ∉ L :=
        (mem_sdiff.1 (eX.symm ⟨y, mem_sdiff.2 ⟨mem_univ _, h⟩⟩).property).2
      rw [dite_eq_right h, dite_eq_right hnot]
      simp
  let p : Equiv.Perm P := ⟨f1, f2, hf12, hf21⟩
  have hpL : ∀ x, p x ∈ L0 ↔ x ∈ L := by
    intro x
    change f1 x ∈ L0 ↔ x ∈ L
    dsimp [f1]
    by_cases h : x ∈ L
    · rw [dite_eq_left h]; exact iff_of_true (eL ⟨x, h⟩).property h
    · rw [dite_eq_right h]
      exact iff_of_false (mem_sdiff.1 (eX ⟨x, mem_sdiff.2 ⟨mem_univ _, h⟩⟩).property).2 h
  have hp_mapL : L.map p.toEmbedding = L0 := by
    ext y; simp only [mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hxL, rfl⟩; exact (hpL x).2 hxL
    · intro hyL0; exact ⟨p.symm y, (hpL _).1 (by simp [hyL0]), by simp⟩
  have hperm : EFL13RankSixCatalogue.permFamily p F = EFL13RankSixCatalogue.family k7_u6_rows := by
    rw [k7_u6_family_eq, hF_eq]
    unfold EFL13RankSixCatalogue.permFamily
    ext N
    simp only [mem_image, mem_insert, mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨M, rfl | ⟨hM2, hMnsub⟩, rfl⟩
      · exact Or.inl hp_mapL
      · right
        refine ⟨by rw [card_map, hM2], fun hsub => hMnsub (fun x hx => ?_)⟩
        exact (hpL x).1 (hsub (mem_map.2 ⟨x, hx, rfl⟩))
    · rintro (rfl | ⟨hN2, hNnsub⟩)
      · exact ⟨L, Or.inl rfl, hp_mapL⟩
      · refine ⟨N.map p.symm.toEmbedding, Or.inr ⟨by rw [card_map, hN2], fun hsub => hNnsub (fun y hy => ?_)⟩, ?_⟩
        · have hy' : p.symm y ∈ L := hsub (mem_map.2 ⟨y, hy, rfl⟩)
          simpa using (hpL (p.symm y)).2 hy'
        · ext z; simp only [mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu
          · intro hz; exact ⟨p.symm z, ⟨z, hz, rfl⟩, by simp⟩
  exact EFL13RankSixCatalogue.colorable_of_permFamily p
    (hperm ▸ EFL13RankSixCatalogue.colors_sound k7_u6_colors_ok)

/-! ## Hulplemma's voor K₇ met `1 ≤ u ≤ 5` -/

/-- In K₇ (`D6 = univ \ L`) geldt `(Anc F L).card + (Out F L).card = 21`. -/
theorem k7_anc_add_out (g : Space F) (h6 : L.card = 6) (hd7 : (D6 F L).card = 7) :
    (Anc F L).card + (Out F L).card = 21 := by
  classical
  have hD6_eq : D6 F L = univ \ L :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_outside_seven h6, hd7])
  have hdisj : Disjoint (Anc F L) (Out F L) := by
    rw [disjoint_left]; intro M hA hO
    exact (mem_filter.1 hA).2.2.1 (mem_filter.1 hO).2
  have hbij : (Anc F L ∪ Out F L).card = ((univ \ L).powersetCard 2).card := by
    apply card_bij (fun M _ => M \ L)
    · intro M hM
      have hMH : M ∈ Hp F L ∧ M ≠ L := by
        rcases mem_union.1 hM with hA | hO
        · exact ⟨mem_filter.2 ⟨(mem_filter.1 hA).1, Or.inr (mem_filter.1 hA).2.2.2⟩, (mem_filter.1 hA).2.1⟩
        · obtain ⟨hMF, hdisjM⟩ := mem_filter.1 hO
          exact ⟨mem_filter.2 ⟨hMF, Or.inr (by rw [sdiff_eq_self_of_disjoint hdisjM]; exact g.size M hMF)⟩,
            fun e => by
              have hsz := g.size M hMF; rw [e] at hdisjM hsz
              have he0 : L = ∅ := disjoint_self.1 hdisjM
              rw [he0] at hsz; simp at hsz⟩
      have hge2 : 2 ≤ (M \ L).card := by
        rcases (mem_filter.1 hMH.1).2 with rfl | h2
        · exact (hMH.2 rfl).elim
        · exact h2
      obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < (M \ L).card)
      have hxD : x ∈ D6 F L := hD6_eq.symm ▸ mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hx).2⟩
      have h2 := d6_all_pairs g h6 hxD hMH.1 hMH.2 (mem_sdiff.1 hx).1
      exact mem_powersetCard.2 ⟨fun z hz => mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩, h2⟩
    · intro M hM N hN heq
      have hMF : M ∈ F := by
        rcases mem_union.1 hM with hA | hO; exact (mem_filter.1 hA).1; exact (mem_filter.1 hO).1
      have hNF : N ∈ F := by
        rcases mem_union.1 hN with hA | hO; exact (mem_filter.1 hA).1; exact (mem_filter.1 hO).1
      have hM2 : 2 ≤ (M \ L).card := by
        rcases mem_union.1 hM with hA | hO
        · exact (mem_filter.1 hA).2.2.2
        · rw [out_sdiff hO]; exact g.size M hMF
      obtain ⟨u, huM, v, hvM, huv⟩ := one_lt_card.1 (by omega : 1 < (M \ L).card)
      have huN : u ∈ N := (mem_sdiff.1 (heq ▸ huM)).1
      have hvN : v ∈ N := (mem_sdiff.1 (heq ▸ hvM)).1
      exact g.eq hMF hNF huv (mem_sdiff.1 huM).1 (mem_sdiff.1 hvM).1 huN hvN
    · intro p hp
      obtain ⟨hpsub, hp2⟩ := mem_powersetCard.1 hp
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hp2
      have hxX : x ∈ univ \ L := hpsub (mem_insert_self _ _)
      have hyX : y ∈ univ \ L := hpsub (mem_insert_of_mem (mem_singleton_self _))
      obtain ⟨N, hNH, hNL, hNeq⟩ := d6_pair_line g h6 (hD6_eq.symm ▸ hxX) (mem_sdiff.1 hyX).2 hxy
      refine ⟨N, ?_, hNeq⟩
      rcases hp_cases hNH with rfl | hA | hO
      · exact (hNL rfl).elim
      · exact mem_union_left _ hA
      · exact mem_union_right _ hO
  rw [card_union_of_disjoint hdisj, card_powersetCard, card_outside_seven h6] at hbij
  exact hbij.trans (by decide)

/-- In K₇ met `1 ≤ u ≤ 5` geeft een buitenmatching `M0` die `Pi` dekt van grootte 3
(of grootte 2 bij `u ≤ 3`) direct een 13-kleuring. -/
theorem k7_colorable_of_m0_ge2 (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hK : K F L = 0) (hu : 0 < u F L) (hu5 : u F L ≤ 5) (hd7 : (D6 F L).card = 7)
    (M0 : Finset Line) (hM0_out : M0 ⊆ Out F L) (hM0_match : IsMatch M0)
    (hM0_pi : ∀ x ∈ Pi F L, ∃ M ∈ M0, x ∈ M)
    (hsz : M0.card = 3 ∨ (M0.card = 2 ∧ u F L ≤ 3)) :
    EFL13Completion.Colorable F := by
  classical
  have hD6_eq : D6 F L = univ \ L :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_outside_seven h6, hd7])
  have hM0_card2 : ∀ M ∈ M0, M.card = 2 := by
    intro M hM
    have hMO := hM0_out hM
    obtain ⟨hMF, hdisj⟩ := mem_filter.1 hMO
    have hge2 := g.size M hMF
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < M.card)
    have hxL : x ∉ L := disjoint_left.1 hdisj hx
    have hMH : M ∈ Hp F L := mem_filter.2 ⟨hMF, Or.inr (by rw [sdiff_eq_self_of_disjoint hdisj]; exact hge2)⟩
    have h2 := d6_all_pairs g h6 (hD6_eq.symm ▸ mem_sdiff.2 ⟨mem_univ _, hxL⟩) hMH (fun e => hxL (e ▸ hx)) hx
    rwa [out_sdiff hMO] at h2
  set Cov := M0.biUnion id
  have hCov_sub : Cov ⊆ univ \ L := by
    intro x hx; obtain ⟨M, hM, hxM⟩ := mem_biUnion.1 hx
    exact mem_sdiff.2 ⟨mem_univ _, disjoint_left.1 (mem_filter.1 (hM0_out hM)).2 hxM⟩
  have hCov_card : Cov.card = 2 * M0.card := by
    have hpd : (M0 : Set Line).PairwiseDisjoint id := fun A hA B hB hne => hM0_match A hA B hB hne
    rw [card_biUnion hpd]; simp only [id_eq]; rw [sum_congr rfl hM0_card2, sum_const]; simp [mul_comm]
  have hD0_eq : (D6 F L).filter (fun x => ∀ M ∈ M0, x ∉ M) = (univ \ L) \ Cov := by
    ext x; simp only [hD6_eq, mem_filter, mem_sdiff, Cov, mem_biUnion, id_eq, not_exists, not_and]
  rcases hsz with h3 | ⟨h2, hu3⟩
  · have hD0_1 : ((D6 F L).filter (fun x => ∀ M ∈ M0, x ∉ M)).card ≤ 2 := by
      rw [hD0_eq, card_sdiff_of_subset hCov_sub, card_outside_seven h6, hCov_card, h3]; omega
    exact colorable_of_d0_le2 g hL h6 hK hu hu5 M0 hM0_out hM0_match hM0_pi hD0_1
  · set D0 := (univ \ L) \ Cov
    have hD0_3 : D0.card = 3 := by
      rw [card_sdiff_of_subset hCov_sub, card_outside_seven h6, hCov_card, h2]
    have hCov4 : Cov.card = 4 := by rw [hCov_card, h2]
    obtain ⟨z1, hz1D0⟩ := card_pos.1 (by omega : 0 < D0.card)
    obtain ⟨z2, z3, hz23, hDer⟩ := card_eq_two.1
      (by rw [card_erase_of_mem hz1D0, hD0_3] : (D0.erase z1).card = 2)
    have hz2D0 : z2 ∈ D0 := mem_of_mem_erase (hDer ▸ mem_insert_self z2 {z3})
    have hz3D0 : z3 ∈ D0 := mem_of_mem_erase (hDer ▸ mem_insert_of_mem (mem_singleton_self z3))
    have hz12 : z1 ≠ z2 := (ne_of_mem_erase (hDer ▸ mem_insert_self z2 {z3})).symm
    have hz13 : z1 ≠ z3 := (ne_of_mem_erase (hDer ▸ mem_insert_of_mem (mem_singleton_self z3))).symm
    have hz1L : z1 ∉ L := (mem_sdiff.1 (mem_sdiff.1 hz1D0).1).2
    have hz2L : z2 ∉ L := (mem_sdiff.1 (mem_sdiff.1 hz2D0).1).2
    have hz3L : z3 ∉ L := (mem_sdiff.1 (mem_sdiff.1 hz3D0).1).2
    have hz1D6 : z1 ∈ D6 F L := hD6_eq.symm ▸ (mem_sdiff.1 hz1D0).1
    have hz3D6 : z3 ∈ D6 F L := hD6_eq.symm ▸ (mem_sdiff.1 hz3D0).1
    obtain ⟨N12, hN12H, hN12L, hN12eq⟩ := d6_pair_line g h6 hz1D6 hz2L hz12
    have hN12_not0 : N12 ∉ insert L M0 := by
      intro h; rcases mem_insert.1 h with rfl | hM
      · exact hN12L rfl
      · exact (mem_sdiff.1 hz1D0).2 (mem_biUnion.2 ⟨N12, hM, (mem_sdiff.1 (hN12eq ▸ mem_insert_self _ _)).1⟩)
    -- Kies x ∈ Cov zó dat de unieke lijn Nx door {z3, x} disjunct is van N12 op Fin 13!
    have hex_x : ∃ x ∈ Cov, ∃ Nx ∈ Hp F L, Nx ≠ L ∧ Nx \ L = {z3, x} ∧ Disjoint N12 Nx := by
      have hne_cov : ∀ x ∈ Cov, z1 ≠ x ∧ z2 ≠ x ∧ z3 ≠ x := fun x hx =>
        ⟨fun e => (mem_sdiff.1 hz1D0).2 (e ▸ hx),
         fun e => (mem_sdiff.1 hz2D0).2 (e ▸ hx),
         fun e => (mem_sdiff.1 hz3D0).2 (e ▸ hx)⟩
      by_cases hN12L_e : N12 ∩ L = ∅
      · obtain ⟨x, hxC⟩ := card_pos.1 (by omega : 0 < Cov.card)
        have hxL : x ∉ L := (mem_sdiff.1 (hCov_sub hxC)).2
        obtain ⟨Nx, hNxH, hNxL, hNxeq⟩ := d6_pair_line g h6 hz3D6 hxL (hne_cov x hxC).2.2
        refine ⟨x, hxC, Nx, hNxH, hNxL, hNxeq, disjoint_of_sdiff_disjoint_and_anc_disjoint (L := L) ?_ ?_⟩
        · rw [hN12eq, hNxeq]; exact disj_pair hz13 (hne_cov x hxC).1 hz23 (hne_cov x hxC).2.1
        · rw [hN12L_e]; exact disjoint_empty_left _
      · obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 hN12L_e
        obtain ⟨haN12, haL⟩ := mem_inter.1 ha
        have hN12L_sub : N12 ∩ L ⊆ {a} := fun b hb =>
          mem_singleton.2 (card_le_one.1 (meet_le g hL (mem_filter.1 hN12H).1 hN12L) b hb a ha)
        obtain ⟨Mav, hMavF, haMav, hz3Mav⟩ := g.complete a z3 (fun e => hz3L (e ▸ haL))
        have hMav_le1 : (Cov.filter (fun x => x ∈ Mav)).card ≤ 1 := by
          rw [card_le_one]; intro x1 hx1 x2 hx2; by_contra h12
          have hx1C := (mem_filter.1 hx1).1
          have hx1L : x1 ∉ L := (mem_sdiff.1 (hCov_sub hx1C)).2
          have hz3x1 : z3 ≠ x1 := (hne_cov x1 hx1C).2.2
          have hz3x2 : z3 ≠ x2 := (hne_cov x2 (mem_filter.1 hx2).1).2.2
          have hMavH : Mav ∈ Hp F L := by
            have hsub : ({z3, x1} : Finset P) ⊆ Mav \ L := by
              intro q hq; rcases mem_insert.1 hq with rfl | hq
              · exact mem_sdiff.2 ⟨hz3Mav, hz3L⟩
              · rw [mem_singleton.1 hq]; exact mem_sdiff.2 ⟨(mem_filter.1 hx1).2, hx1L⟩
            have hc := card_le_card hsub; rw [card_pair hz3x1] at hc
            exact mem_filter.2 ⟨hMavF, Or.inr hc⟩
          have hMav2 := d6_all_pairs g h6 hz3D6 hMavH (fun e => hz3L (e ▸ hz3Mav)) hz3Mav
          have hsub3 : ({z3, x1, x2} : Finset P) ⊆ Mav \ L := by
            intro q hq; simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl | rfl
            · exact mem_sdiff.2 ⟨hz3Mav, hz3L⟩
            · exact mem_sdiff.2 ⟨(mem_filter.1 hx1).2, hx1L⟩
            · exact mem_sdiff.2 ⟨(mem_filter.1 hx2).2, (mem_sdiff.1 (hCov_sub (mem_filter.1 hx2).1)).2⟩
          have hc := card_le_card hsub3
          rw [card_insert_of_notMem (by simp [hz3x1, hz3x2]), card_pair h12] at hc
          omega
        have hsp := card_filter_add_card_filter_not (s := Cov) (fun x => x ∈ Mav)
        obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < (Cov.filter (fun x => x ∉ Mav)).card)
        obtain ⟨hxC, hxnot⟩ := mem_filter.1 hx
        have hxL : x ∉ L := (mem_sdiff.1 (hCov_sub hxC)).2
        obtain ⟨Nx, hNxH, hNxL, hNxeq⟩ := d6_pair_line g h6 hz3D6 hxL (hne_cov x hxC).2.2
        have ha_not_Nx : a ∉ Nx := fun haNx => by
          have hEq := g.eq (mem_filter.1 hNxH).1 hMavF (fun e : a = z3 => hz3L (e ▸ haL))
            haNx (mem_sdiff.1 (hNxeq ▸ mem_insert_self _ _)).1 haMav hz3Mav
          exact hxnot (hEq ▸ (mem_sdiff.1 (hNxeq ▸ mem_insert_of_mem (mem_singleton_self _))).1)
        refine ⟨x, hxC, Nx, hNxH, hNxL, hNxeq, disjoint_of_sdiff_disjoint_and_anc_disjoint (L := L) ?_ ?_⟩
        · rw [hN12eq, hNxeq]; exact disj_pair hz13 (hne_cov x hxC).1 hz23 (hne_cov x hxC).2.1
        · rw [disjoint_left]; intro b hb1 hb2
          have hba : b = a := mem_singleton.1 (hN12L_sub hb1)
          exact ha_not_Nx (hba ▸ (mem_inter.1 hb2).1)
    obtain ⟨x, hxC, Nx, hNxH, hNxL, hNxeq, hdisj⟩ := hex_x
    have hz3x : z3 ≠ x := fun e => (mem_sdiff.1 hz3D0).2 (e ▸ hxC)
    have hNx_not0 : Nx ∉ insert L M0 := by
      intro h; rcases mem_insert.1 h with rfl | hM
      · exact hNxL rfl
      · exact (mem_sdiff.1 hz3D0).2 (mem_biUnion.2 ⟨Nx, hM, (mem_sdiff.1 (hNxeq ▸ mem_insert_self _ _)).1⟩)
    refine colorable_of_c1_cover g hL h6 hK hu M0 hM0_out hM0_match hM0_pi {N12, Nx} ?_
      (match_two hdisj) ?_ ?_
    · intro M hM; rcases mem_insert.1 hM with rfl | hM
      · exact mem_sdiff.2 ⟨hN12H, hN12_not0⟩
      · rw [mem_singleton.1 hM]; exact mem_sdiff.2 ⟨hNxH, hNx_not0⟩
    · intro q hqD
      by_cases hqC : q ∈ Cov
      · obtain ⟨M, hM, hqM⟩ := mem_biUnion.1 hqC; exact Or.inl ⟨M, hM, hqM⟩
      · have hqD0 : q ∈ D0 := mem_sdiff.2 ⟨hD6_eq ▸ hqD, hqC⟩
        by_cases e1 : q = z1
        · rw [e1]; exact Or.inr ⟨N12, mem_insert_self _ _, (mem_sdiff.1 (hN12eq ▸ mem_insert_self _ _)).1⟩
        · have hq23 : q ∈ ({z2, z3} : Finset P) := hDer ▸ mem_erase.2 ⟨e1, hqD0⟩
          rcases mem_insert.1 hq23 with hq2 | hq23
          · rw [hq2]; exact Or.inr ⟨N12, mem_insert_self _ _,
              (mem_sdiff.1 (hN12eq ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
          · rw [mem_singleton.1 hq23]
            exact Or.inr ⟨Nx, mem_insert_of_mem (mem_singleton_self _),
              (mem_sdiff.1 (hNxeq ▸ mem_insert_self _ _)).1⟩
    · have := free_card_pair_lines h6 (by rw [hN12eq, card_pair hz12]) (by rw [hNxeq, card_pair hz3x])
      omega

/-- Een 6-punten-deelgraaf van `Out` met minimumgraad ≥ 3 bevat altijd een 3-matching. -/
theorem k7_match3_of_deg_ge3 (g : Space F) (h6 : L.card = 6) (hd7 : (D6 F L).card = 7)
    (S : Finset P) (_hSX : S ⊆ univ \ L) (hS6 : S.card = 6)
    (hdeg : ∀ x ∈ S, 3 ≤ (S.filter (fun y => ({x, y} : Line) ∈ Out F L)).card) :
    ∃ M0 ⊆ Out F L, IsMatch M0 ∧ M0.card = 3 ∧ ∀ x ∈ S, ∃ M ∈ M0, x ∈ M := by
  classical
  have hD6_eq : D6 F L = univ \ L :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_outside_seven h6, hd7])
  set G := (Out F L).filter (fun M => M ⊆ S ∧ M.card = 2)
  obtain ⟨M, hMmem, hmax⟩ := (G.powerset.filter IsMatch).exists_max_image Finset.card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset G, by simp [IsMatch]⟩⟩
  obtain ⟨hMG', hMm⟩ := mem_filter.1 hMmem
  have hMG : M ⊆ G := mem_powerset.1 hMG'
  have hM_out : M ⊆ Out F L := fun e he => (mem_filter.1 (hMG he)).1
  have hM_sub : ∀ e ∈ M, e ⊆ S := fun e he => (mem_filter.1 (hMG he)).2.1
  have hM_2 : ∀ e ∈ M, e.card = 2 := fun e he => (mem_filter.1 (hMG he)).2.2
  have hmax' : ∀ M', M' ⊆ G → IsMatch M' → M'.card ≤ M.card :=
    fun M' h1 h2 => hmax M' (mem_filter.2 ⟨mem_powerset.2 h1, h2⟩)
  have hCov_card : (M.biUnion id).card = 2 * M.card := by
    have hpd : (M : Set Line).PairwiseDisjoint id := fun A hA B hB hne => hMm A hA B hB hne
    rw [card_biUnion hpd]; simp only [id_eq]; rw [sum_congr rfl hM_2, sum_const]; simp [mul_comm]
  have hCov_sub : M.biUnion id ⊆ S := fun z hz => by
    obtain ⟨e, he, hze⟩ := mem_biUnion.1 hz; exact hM_sub e he hze
  have hMle3 : M.card ≤ 3 := by have := card_le_card hCov_sub; omega
  have hM3 : M.card = 3 := by
    by_contra hlt3
    have hcases : M.card = 0 ∨ M.card = 1 ∨ M.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · obtain ⟨x, hxS⟩ := card_pos.1 (by omega : 0 < S.card)
      obtain ⟨y, hy⟩ := card_pos.1 (by have := hdeg x hxS; omega :
        0 < (S.filter (fun y => ({x, y} : Line) ∈ Out F L)).card)
      obtain ⟨hyS, hxyO⟩ := mem_filter.1 hy
      have hxy : x ≠ y := by
        intro e; rw [e] at hxyO; have := g.size {y, y} (mem_filter.1 hxyO).1; simp at this
      have heG : ({x, y} : Line) ∈ G := mem_filter.2 ⟨hxyO, fun z hz => by
        rcases mem_insert.1 hz with rfl | hz; exact hxS; rw [mem_singleton.1 hz]; exact hyS, card_pair hxy⟩
      have h1le := hmax' {{x, y}} (singleton_subset_iff.2 heG) (by simp [IsMatch])
      rw [card_singleton] at h1le; omega
    · obtain ⟨e1, he1Eq⟩ := card_eq_one.1 h1
      have he1M : e1 ∈ M := he1Eq ▸ mem_singleton_self e1
      have hrem4 : (S \ e1).card = 4 := by
        rw [card_sdiff_of_subset (hM_sub e1 he1M), hS6, hM_2 e1 he1M]
      obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < (S \ e1).card)
      obtain ⟨hxS, hxe1⟩ := mem_sdiff.1 hx
      have hnb : ((S.filter (fun y => ({x, y} : Line) ∈ Out F L)) \ e1).card ≥ 1 := by
        have h1 := hdeg x hxS
        have hcov : S.filter (fun y => ({x, y} : Line) ∈ Out F L) ⊆
            ((S.filter (fun y => ({x, y} : Line) ∈ Out F L)) \ e1) ∪ e1 := fun z hz =>
          if h : z ∈ e1 then mem_union_right _ h else mem_union_left _ (mem_sdiff.2 ⟨hz, h⟩)
        have := (card_le_card hcov).trans (card_union_le _ _)
        have := hM_2 e1 he1M; omega
      obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < ((S.filter (fun y => ({x, y} : Line) ∈ Out F L)) \ e1).card)
      obtain ⟨hyf, hye1⟩ := mem_sdiff.1 hy
      obtain ⟨hyS, hxyO⟩ := mem_filter.1 hyf
      have hxy : x ≠ y := by
        intro e; rw [e] at hxyO; have := g.size {y, y} (mem_filter.1 hxyO).1; simp at this
      have hdisj : Disjoint ({x, y} : Line) e1 := by
        rw [disjoint_left]; intro z hz; rcases mem_insert.1 hz with rfl | hz
        · exact hxe1
        · rw [mem_singleton.1 hz]; exact hye1
      have heG : ({x, y} : Line) ∈ G := mem_filter.2 ⟨hxyO, fun z hz => by
        rcases mem_insert.1 hz with rfl | hz; exact hxS; rw [mem_singleton.1 hz]; exact hyS, card_pair hxy⟩
      have hsub2 : ({({x, y} : Line), e1} : Finset Line) ⊆ G := by
        intro e he; rcases mem_insert.1 he with rfl | he
        · exact heG
        · rw [mem_singleton.1 he]; exact hMG he1M
      have hne_e : ({x, y} : Line) ≠ e1 := fun h => hxe1 (h ▸ mem_insert_self _ _)
      have := hmax' {{x, y}, e1} hsub2 (match_two hdisj)
      rw [card_pair hne_e] at this; omega
    · obtain ⟨e1, e2, he12, hMeq⟩ := card_eq_two.1 h2
      have he1M : e1 ∈ M := hMeq ▸ mem_insert_self _ _
      have he2M : e2 ∈ M := hMeq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hdisj12 : Disjoint e1 e2 := hMm e1 he1M e2 he2M he12
      have hUeq : M.biUnion id = e1 ∪ e2 := by rw [hMeq]; ext z; simp
      have hrem2 : (S \ (e1 ∪ e2)).card = 2 := by
        rw [card_sdiff_of_subset (hUeq ▸ hCov_sub), hS6, ← hUeq, hCov_card, h2]
      obtain ⟨x, y, hxy, hRemEq⟩ := card_eq_two.1 hrem2
      have hxRem : x ∈ S \ (e1 ∪ e2) := hRemEq ▸ mem_insert_self _ _
      have hyRem : y ∈ S \ (e1 ∪ e2) := hRemEq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hxS : x ∈ S := (mem_sdiff.1 hxRem).1
      have hyS : y ∈ S := (mem_sdiff.1 hyRem).1
      have hxU : x ∉ e1 ∪ e2 := (mem_sdiff.1 hxRem).2
      have hyU : y ∉ e1 ∪ e2 := (mem_sdiff.1 hyRem).2
      have hxy_notO : ({x, y} : Line) ∉ Out F L := by
        intro hxyO
        have hdisj_x1 : Disjoint ({x, y} : Line) e1 := by
          rw [disjoint_left]; intro z hz hz1; rcases mem_insert.1 hz with rfl | hz
          · exact hxU (mem_union_left _ hz1)
          · rw [mem_singleton.1 hz] at hz1; exact hyU (mem_union_left _ hz1)
        have hdisj_x2 : Disjoint ({x, y} : Line) e2 := by
          rw [disjoint_left]; intro z hz hz2; rcases mem_insert.1 hz with rfl | hz
          · exact hxU (mem_union_right _ hz2)
          · rw [mem_singleton.1 hz] at hz2; exact hyU (mem_union_right _ hz2)
        have heG : ({x, y} : Line) ∈ G := mem_filter.2 ⟨hxyO, fun z hz => by
          rcases mem_insert.1 hz with rfl | hz; exact hxS; rw [mem_singleton.1 hz]; exact hyS, card_pair hxy⟩
        have hsub3 : ({({x, y} : Line), e1, e2} : Finset Line) ⊆ G := by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · exact heG
          · exact hMG he1M
          · exact hMG he2M
        have hne1 : ({x, y} : Line) ≠ e1 := fun h => hxU (mem_union_left _ (h ▸ mem_insert_self _ _))
        have hne2 : ({x, y} : Line) ≠ e2 := fun h => hxU (mem_union_right _ (h ▸ mem_insert_self _ _))
        have := hmax' {{x, y}, e1, e2} hsub3 (match_three hdisj_x1 hdisj_x2 hdisj12)
        rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair he12] at this
        omega
      -- Alle buren van x en y in S liggen in e1 ∪ e2!
      have hNx_sub : S.filter (fun z => ({x, z} : Line) ∈ Out F L) ⊆ e1 ∪ e2 := by
        intro z hz; obtain ⟨hzS, hxzO⟩ := mem_filter.1 hz
        by_contra hnot
        have hzRem : z ∈ ({x, y} : Finset P) := hRemEq ▸ mem_sdiff.2 ⟨hzS, hnot⟩
        rcases mem_insert.1 hzRem with hzx | hzRem
        · rw [hzx] at hxzO; have := g.size {x, x} (mem_filter.1 hxzO).1; simp at this
        · rw [mem_singleton.1 hzRem] at hxzO; exact hxy_notO hxzO
      have hNy_sub : S.filter (fun z => ({y, z} : Line) ∈ Out F L) ⊆ e1 ∪ e2 := by
        intro z hz; obtain ⟨hzS, hyzO⟩ := mem_filter.1 hz
        by_contra hnot
        have hzRem : z ∈ ({x, y} : Finset P) := hRemEq ▸ mem_sdiff.2 ⟨hzS, hnot⟩
        rcases mem_insert.1 hzRem with hzx | hzRem
        · rw [hzx] at hyzO; exact hxy_notO ((pair_comm x y).symm ▸ hyzO)
        · rw [mem_singleton.1 hzRem] at hyzO
          have := g.size {y, y} (mem_filter.1 hyzO).1; simp at this
      have haug : ∀ (ea eb : Line), ea ∈ M → eb ∈ M → Disjoint ea eb →
          3 ≤ (ea.filter (fun z => ({x, z} : Line) ∈ Out F L)).card +
              (ea.filter (fun z => ({y, z} : Line) ∈ Out F L)).card → False := by
        intro ea eb heaM hebM hdisj_ab hsum3
        obtain ⟨u, v, huv, heaeq⟩ := card_eq_two.1 (hM_2 ea heaM)
        have huS : u ∈ S := hM_sub ea heaM (heaeq ▸ mem_insert_self _ _)
        have hvS : v ∈ S := hM_sub ea heaM (heaeq ▸ mem_insert_of_mem (mem_singleton_self _))
        have hu_eb : u ∉ eb := disjoint_left.1 hdisj_ab (heaeq ▸ mem_insert_self _ _)
        have hv_eb : v ∉ eb := disjoint_left.1 hdisj_ab (heaeq ▸ mem_insert_of_mem (mem_singleton_self _))
        have hx_eb : x ∉ eb := fun h => hxU (by
          rcases mem_insert.1 (hMeq ▸ hebM) with rfl | hb
          · exact mem_union_left _ h
          · rw [mem_singleton.1 hb] at h; exact mem_union_right _ h)
        have hy_eb : y ∉ eb := fun h => hyU (by
          rcases mem_insert.1 (hMeq ▸ hebM) with rfl | hb
          · exact mem_union_left _ h
          · rw [mem_singleton.1 hb] at h; exact mem_union_right _ h)
        have hea_subU : ea ⊆ e1 ∪ e2 := fun z hz => by
          rcases mem_insert.1 (hMeq ▸ heaM) with rfl | ha
          · exact mem_union_left _ hz
          · rw [mem_singleton.1 ha] at hz; exact mem_union_right _ hz
        have hxu : x ≠ u := fun e => hxU (hea_subU (e ▸ heaeq ▸ mem_insert_self _ _))
        have hxv : x ≠ v := fun e => hxU (hea_subU (e ▸ heaeq ▸ mem_insert_of_mem (mem_singleton_self _)))
        have hyu : y ≠ u := fun e => hyU (hea_subU (e ▸ heaeq ▸ mem_insert_self _ _))
        have hyv : y ≠ v := fun e => hyU (hea_subU (e ▸ heaeq ▸ mem_insert_of_mem (mem_singleton_self _)))
        have hstep : ∀ (p q : P), p ∈ S → q ∈ S → p ≠ q → x ≠ p → x ≠ q → y ≠ p → y ≠ q →
            p ∉ eb → q ∉ eb → ({x, p} : Line) ∈ Out F L → ({y, q} : Line) ∈ Out F L → False := by
          intro p q hpS hqS hpq hxp hxq hyp hyq hpeb hqeb hxpO hyqO
          have d1 : Disjoint ({x, p} : Line) {y, q} := disj_pair hxy hxq hyp.symm hpq
          have d2 : Disjoint ({x, p} : Line) eb := by
            rw [disjoint_left]; intro z hz; rcases mem_insert.1 hz with rfl | hz
            · exact hx_eb
            · rw [mem_singleton.1 hz]; exact hpeb
          have d3 : Disjoint ({y, q} : Line) eb := by
            rw [disjoint_left]; intro z hz; rcases mem_insert.1 hz with rfl | hz
            · exact hy_eb
            · rw [mem_singleton.1 hz]; exact hqeb
          have hG1 : ({x, p} : Line) ∈ G := mem_filter.2 ⟨hxpO, fun z hz => by
            rcases mem_insert.1 hz with rfl | hz; exact hxS; rw [mem_singleton.1 hz]; exact hpS, card_pair hxp⟩
          have hG2 : ({y, q} : Line) ∈ G := mem_filter.2 ⟨hyqO, fun z hz => by
            rcases mem_insert.1 hz with rfl | hz; exact hyS; rw [mem_singleton.1 hz]; exact hqS, card_pair hyq⟩
          let M3 : Finset Line := {{x, p}, {y, q}, eb}
          have hsub3 : M3 ⊆ G := by
            intro e he; simp only [M3, mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl; exact hG1; exact hG2; exact hMG hebM
          have hne12 : ({x, p} : Line) ≠ {y, q} := fun h =>
            disjoint_left.1 d1 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
          have hne13 : ({x, p} : Line) ≠ eb := fun h => hx_eb (h ▸ mem_insert_self _ _)
          have hne23 : ({y, q} : Line) ≠ eb := fun h => hy_eb (h ▸ mem_insert_self _ _)
          have h3card : M3.card = 3 := by
            dsimp only [M3]
            rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23]
          have h3le : M3.card ≤ M.card := hmax' M3 hsub3 (match_three d1 d2 d3)
          omega
        have hcard_f : ∀ w, (ea.filter (fun z => ({w, z} : Line) ∈ Out F L)).card =
            (if ({w, u} : Line) ∈ Out F L then 1 else 0) +
            (if ({w, v} : Line) ∈ Out F L then 1 else 0) := by
          intro w; rw [heaeq, filter_insert, filter_singleton]
          by_cases h1 : ({w, u} : Line) ∈ Out F L <;> by_cases h2 : ({w, v} : Line) ∈ Out F L
          · simp [h1, h2, card_pair huv]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        rw [hcard_f x, hcard_f y] at hsum3
        by_cases hxuO : ({x, u} : Line) ∈ Out F L
        · by_cases hyvO : ({y, v} : Line) ∈ Out F L
          · exact hstep u v huS hvS huv hxu hxv hyu hyv hu_eb hv_eb hxuO hyvO
          · simp only [ite_eq_left hxuO, ite_eq_right hyvO] at hsum3
            by_cases hxvO : ({x, v} : Line) ∈ Out F L
            · by_cases hyuO : ({y, u} : Line) ∈ Out F L
              · exact hstep v u hvS huS huv.symm hxv hxu hyv hyu hv_eb hu_eb hxvO hyuO
              · simp only [ite_eq_left hxvO, ite_eq_right hyuO] at hsum3; omega
            · simp only [ite_eq_right hxvO] at hsum3; split_ifs at hsum3 <;> omega
        · simp only [ite_eq_right hxuO] at hsum3
          by_cases hxvO : ({x, v} : Line) ∈ Out F L
          · by_cases hyuO : ({y, u} : Line) ∈ Out F L
            · exact hstep v u hvS huS huv.symm hxv hxu hyv hyu hv_eb hu_eb hxvO hyuO
            · simp only [ite_eq_left hxvO, ite_eq_right hyuO] at hsum3; split_ifs at hsum3 <;> omega
          · simp only [ite_eq_right hxvO] at hsum3; split_ifs at hsum3 <;> omega
      have hsplit_x : (e1.filter (fun z => ({x, z} : Line) ∈ Out F L)).card +
          (e2.filter (fun z => ({x, z} : Line) ∈ Out F L)).card ≥ 3 := by
        have hsub : S.filter (fun z => ({x, z} : Line) ∈ Out F L) ⊆
            e1.filter (fun z => ({x, z} : Line) ∈ Out F L) ∪
            e2.filter (fun z => ({x, z} : Line) ∈ Out F L) := by
          intro z hz; rcases mem_union.1 (hNx_sub hz) with h1 | h2
          · exact mem_union_left _ (mem_filter.2 ⟨h1, (mem_filter.1 hz).2⟩)
          · exact mem_union_right _ (mem_filter.2 ⟨h2, (mem_filter.1 hz).2⟩)
        have := (hdeg x hxS).trans ((card_le_card hsub).trans (card_union_le _ _)); omega
      have hsplit_y : (e1.filter (fun z => ({y, z} : Line) ∈ Out F L)).card +
          (e2.filter (fun z => ({y, z} : Line) ∈ Out F L)).card ≥ 3 := by
        have hsub : S.filter (fun z => ({y, z} : Line) ∈ Out F L) ⊆
            e1.filter (fun z => ({y, z} : Line) ∈ Out F L) ∪
            e2.filter (fun z => ({y, z} : Line) ∈ Out F L) := by
          intro z hz; rcases mem_union.1 (hNy_sub hz) with h1 | h2
          · exact mem_union_left _ (mem_filter.2 ⟨h1, (mem_filter.1 hz).2⟩)
          · exact mem_union_right _ (mem_filter.2 ⟨h2, (mem_filter.1 hz).2⟩)
        have := (hdeg y hyS).trans ((card_le_card hsub).trans (card_union_le _ _)); omega
      by_cases h3e1 : 3 ≤ (e1.filter (fun z => ({x, z} : Line) ∈ Out F L)).card +
          (e1.filter (fun z => ({y, z} : Line) ∈ Out F L)).card
      · exact haug e1 e2 he1M he2M hdisj12 h3e1
      · exact haug e2 e1 he2M he1M hdisj12.symm (by omega)
  have hCov_eq : M.biUnion id = S := eq_of_subset_of_card_le hCov_sub (by rw [hCov_card, hM3, hS6])
  refine ⟨M, hM_out, hMm, hM3, fun x hxS => ?_⟩
  obtain ⟨e, heM, hxe⟩ := mem_biUnion.1 (hCov_eq.symm ▸ hxS)
  exact ⟨e, heM, hxe⟩

/-! ## Hoofdstelling voor K₇ (`(D6 F L).card = 7`, alle `1 ≤ u ≤ 6`) -/

theorem c1_colorable_d6_eq7 (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hK : K F L = 0) (hu : 0 < u F L) (hd7 : (D6 F L).card = 7) :
    EFL13Completion.Colorable F := by
  classical
  have hseven := card_outside_seven h6
  have hD6_eq : D6 F L = univ \ L :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [hseven, hd7])
  by_cases hu6 : u F L = 6
  · exact k7_u6_colorable g hL h6 hd7 hu6
  · have hu5 : u F L ≤ 5 := by unfold u at *; omega
    -- Hulplemma: voor elke x ∈ univ \ L is o F L x gelijk aan het aantal y ≠ x met {x, y} ∈ Out F L.
    have ho_eq_nb : ∀ x ∈ univ \ L,
        ((univ \ L).filter (fun y => ({x, y} : Line) ∈ Out F L)).card = o F L x := by
      intro x hxX
      have hxL : x ∉ L := (mem_sdiff.1 hxX).2
      apply card_bij (fun y _ => ({x, y} : Line))
      · intro y hy; exact mem_thru.2 ⟨(mem_filter.1 hy).2, mem_insert_self _ _⟩
      · intro y1 hy1 y2 hy2 heq
        have hxy1 : x ≠ y1 := fun e => by
          rw [e] at hy1; have := g.size {y1, y1} (mem_filter.1 (mem_filter.1 hy1).2).1; simp at this
        have hy1_in : y1 ∈ ({x, y2} : Line) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.1 hy1_in with h | h
        · exact (hxy1 h.symm).elim
        · exact mem_singleton.1 h
      · intro M hMt
        obtain ⟨hMO, hxM⟩ := mem_thru.1 hMt
        have hMH : M ∈ Hp F L := mem_filter.2 ⟨(mem_filter.1 hMO).1,
          Or.inr (by rw [out_sdiff hMO]; exact g.size M (mem_filter.1 hMO).1)⟩
        have hM2 := d6_all_pairs g h6 (hD6_eq.symm ▸ hxX) hMH (fun e => hxL (e ▸ hxM)) hxM
        rw [out_sdiff hMO] at hM2
        obtain ⟨y, hyM⟩ := card_pos.1 (by rw [card_erase_of_mem hxM, hM2]; omega : 0 < (M.erase x).card)
        have hyx : y ≠ x := ne_of_mem_erase hyM
        have hyL : y ∉ L := disjoint_left.1 (mem_filter.1 hMO).2 (mem_of_mem_erase hyM)
        have hMeq : ({x, y} : Line) = M := eq_of_subset_of_card_le (by
          intro z hz; rcases mem_insert.1 hz with rfl | hz
          · exact hxM
          · rw [mem_singleton.1 hz]; exact mem_of_mem_erase hyM) (by rw [hM2, card_pair hyx.symm])
        exact ⟨y, mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hyL⟩, hMeq.symm ▸ hMO⟩, hMeq⟩
    -- Hulplemma: voor elke 6-deelverzameling S ⊆ univ \ L met o(x) ≥ 4 voor alle x ∈ S geeft
    -- k7_match3_of_deg_ge3 direct een 3-matching die S dekt!
    have hmatch3_of_o4 : ∀ (S : Finset P), S ⊆ univ \ L → S.card = 6 →
        Pi F L ⊆ S → (∀ x ∈ S, 4 ≤ o F L x) → EFL13Completion.Colorable F := by
      intro S hSX hS6 hPiS ho4
      have hdeg3 : ∀ x ∈ S, 3 ≤ (S.filter (fun y => ({x, y} : Line) ∈ Out F L)).card := by
        intro x hxS
        have hrem1 : ((univ \ L) \ S).card = 1 := by rw [card_sdiff_of_subset hSX, hseven, hS6]
        have hcov : (univ \ L).filter (fun y => ({x, y} : Line) ∈ Out F L) ⊆
            S.filter (fun y => ({x, y} : Line) ∈ Out F L) ∪ ((univ \ L) \ S) := by
          intro y hy; by_cases hyS : y ∈ S
          · exact mem_union_left _ (mem_filter.2 ⟨hyS, (mem_filter.1 hy).2⟩)
          · exact mem_union_right _ (mem_sdiff.2 ⟨(mem_filter.1 hy).1, hyS⟩)
        have hle := (card_le_card hcov).trans (card_union_le _ _)
        rw [ho_eq_nb x (hSX hxS), hrem1] at hle
        have := ho4 x hxS; omega
      obtain ⟨M0, hM0_out, hM0_match, hM0_3, hM0_cov⟩ := k7_match3_of_deg_ge3 g h6 hd7 S hSX hS6 hdeg3
      exact k7_colorable_of_m0_ge2 g hL h6 hK hu hu5 hd7 M0 hM0_out hM0_match
        (fun x hx => hM0_cov x (hPiS hx)) (Or.inl hM0_3)
    -- Geval 1: u ∈ {4, 5} (q ≤ 2): elk punt heeft anc_deg ≤ 2, dus o ≥ 4!
    by_cases hu4 : 4 ≤ u F L
    · have hPi6 : (Pi F L).card ≤ 6 := pi_card_le_six g hL h6
      have hPi_sub : Pi F L ⊆ univ \ L := filter_subset _ _
      obtain ⟨z0, hz0⟩ := card_pos.1
        (by rw [card_sdiff_of_subset hPi_sub, hseven]; omega : 0 < ((univ \ L) \ Pi F L).card)
      obtain ⟨hz0X, hz0Pi⟩ := mem_sdiff.1 hz0
      refine hmatch3_of_o4 ((univ \ L).erase z0) (erase_subset _ _)
        (by rw [card_erase_of_mem hz0X, hseven]) (fun x hx => mem_erase.2 ⟨fun e => hz0Pi (e ▸ hx), hPi_sub hx⟩) ?_
      intro x hx
      have hxX : x ∈ univ \ L := mem_of_mem_erase hx
      have hxL : x ∉ L := (mem_sdiff.1 hxX).2
      have hanc2 : (thru (Anc F L) x).card ≤ 2 := by
        have hle : (thru (Anc F L) x).card ≤ (L.filter (fun a => 0 < r F L a)).card := by
          apply countVia _ _ (fun N a => a ∈ N)
          · intro N hN
            have hNA := (mem_thru.1 hN).1
            obtain ⟨a, haN, haL⟩ := not_disjoint_iff.1 (mem_filter.1 hNA).2.2.1
            exact ⟨a, mem_filter.2 ⟨haL, card_pos.2 ⟨N, mem_thru.2 ⟨hNA, haN⟩⟩⟩, haN⟩
          · intro N1 hN1 N2 hN2 a ha haN1 haN2
            have haL := (mem_filter.1 ha).1
            exact g.eq (mem_filter.1 (mem_thru.1 hN1).1).1 (mem_filter.1 (mem_thru.1 hN2).1).1
              (fun e : a = x => hxL (e ▸ haL)) haN1 (mem_thru.1 hN1).2 haN2 (mem_thru.1 hN2).2
        unfold u at hu4; omega
      have hxD : x ∈ D6 F L := hD6_eq.symm ▸ hxX
      have hdeg6 : (thru (Anc F L) x).card + o F L x = 6 := (mem_filter.1 hxD).2
      omega
    · have hu3 : u F L ≤ 3 := by omega
      -- Geval 2: |Pi| = 6: elk punt van Pi heeft o ≥ 5 (≥ 4) → hmatch3_of_o4 op S = Pi!
      by_cases hPi6 : (Pi F L).card = 6
      · exact hmatch3_of_o4 (Pi F L) (filter_subset _ _) hPi6 (Subset.refl _)
          (fun x hx => by have := pi_o_ge_five_of_ge_five g hL h6 (by omega) x hx; omega)
      -- Geval 3: |Pi| = 5: min(anc_deg(u1), anc_deg(u2)) ≤ 3 → 3-matching op Pi ∪ {u1}!
      by_cases hPi5 : (Pi F L).card = 5
      · have hPi_sub : Pi F L ⊆ univ \ L := filter_subset _ _
        have ho5 : ∀ x ∈ Pi F L, 5 ≤ o F L x := pi_o_ge_five_of_ge_five g hL h6 (by omega)
        have hrem2 : ((univ \ L) \ Pi F L).card = 2 := by
          rw [card_sdiff_of_subset hPi_sub, hseven, hPi5]
        obtain ⟨u1, u2, hu12, hRemEq⟩ := card_eq_two.1 hrem2
        have hu1X : u1 ∈ univ \ L := (mem_sdiff.1 (hRemEq ▸ mem_insert_self _ _)).1
        have hu2X : u2 ∈ univ \ L := (mem_sdiff.1 (hRemEq ▸ mem_insert_of_mem (mem_singleton_self _))).1
        have hu1nPi : u1 ∉ Pi F L := (mem_sdiff.1 (hRemEq ▸ mem_insert_self _ _)).2
        have hu2nPi : u2 ∉ Pi F L := (mem_sdiff.1 (hRemEq ▸ mem_insert_of_mem (mem_singleton_self _))).2
        -- Bewijs dat er een a0 met r(a0) ≥ 2 bestaat, zodat elk x ∈ Pi precies anc_deg = 1 en o = 5 heeft.
        have hex_r2 : ∃ a0 ∈ L, 2 ≤ r F L a0 := by
          by_contra hno; push Not at hno
          have hall_o6 : ∀ x ∈ Pi F L, (thru (Anc F L) x).card = 0 := by
            intro x hx
            obtain ⟨-, a, haL, -, hneed⟩ := mem_filter.1 hx
            have hra1 : r F L a ≤ 1 := by have := hno a haL; omega
            have hxD : x ∈ D6 F L := hD6_eq.symm ▸ hPi_sub hx
            have hdeg6 : (thru (Anc F L) x).card + o F L x = 6 := (mem_filter.1 hxD).2
            unfold need at hneed; omega
          have hAnc1 : (Anc F L).card ≤ 1 := by
            rw [card_le_one]; intro M hM N hN
            have hMsub : M \ L ⊆ {u1, u2} := fun z hz => by
              rw [← hRemEq]; refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩, fun hzPi => ?_⟩
              have h0 := hall_o6 z hzPi
              have hpos : 0 < (thru (Anc F L) z).card := card_pos.2 ⟨M, mem_thru.2 ⟨hM, (mem_sdiff.1 hz).1⟩⟩
              omega
            have hNsub : N \ L ⊆ {u1, u2} := fun z hz => by
              rw [← hRemEq]; refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩, fun hzPi => ?_⟩
              have h0 := hall_o6 z hzPi
              have hpos : 0 < (thru (Anc F L) z).card := card_pos.2 ⟨N, mem_thru.2 ⟨hN, (mem_sdiff.1 hz).1⟩⟩
              omega
            have hMeq : M \ L = {u1, u2} := eq_of_subset_of_card_le hMsub
              (by rw [card_pair hu12]; exact (mem_filter.1 hM).2.2.2)
            have hNeq : N \ L = {u1, u2} := eq_of_subset_of_card_le hNsub
              (by rw [card_pair hu12]; exact (mem_filter.1 hN).2.2.2)
            exact g.eq (mem_filter.1 hM).1 (mem_filter.1 hN).1 hu12
              (mem_sdiff.1 (hMeq ▸ mem_insert_self _ _)).1
              (mem_sdiff.1 (hMeq ▸ mem_insert_of_mem (mem_singleton_self _))).1
              (mem_sdiff.1 (hNeq ▸ mem_insert_self _ _)).1
              (mem_sdiff.1 (hNeq ▸ mem_insert_of_mem (mem_singleton_self _))).1
          have hsum := anc_card_eq_sum_r g hL
          have hU_ge3 : 3 ≤ (L.filter (fun a => 0 < r F L a)).card := by unfold u at hu3; omega
          have hlow : (L.filter (fun a => 0 < r F L a)).card ≤ ∑ a ∈ L.filter (fun a => 0 < r F L a), r F L a := by
            simpa using card_nsmul_le_sum (L.filter (fun a => 0 < r F L a)) (r F L) 1
              (fun a ha => (mem_filter.1 ha).2)
          have hle := sum_le_sum_of_subset (f := r F L) (filter_subset (fun a => 0 < r F L a) L)
          omega
        obtain ⟨a0, ha0L, hr0⟩ := hex_r2
        have hPi_anc1 : ∀ x ∈ Pi F L, (thru (Anc F L) x).card = 1 := by
          intro x hx
          have hxD : x ∈ D6 F L := hD6_eq.symm ▸ hPi_sub hx
          have hdeg6 : (thru (Anc F L) x).card + o F L x = 6 := (mem_filter.1 hxD).2
          have hge5 := ho5 x hx
          have hpos : 1 ≤ (thru (Anc F L) x).card := by
            by_contra h0
            have hnc0 : ¬ covered F L a0 x := by
              rintro ⟨N, hNA, -, hxN⟩
              have : 1 ≤ (thru (Anc F L) x).card := card_pos.2 ⟨N, mem_thru.2 ⟨hNA, hxN⟩⟩
              omega
            have hdem : (a0, x) ∈ demand F L :=
              mem_filter.2 ⟨mem_product.2 ⟨ha0L, hPi_sub hx⟩, show 0 < r F L a0 by omega, hnc0⟩
            have hle1 := need_le_one_of_K_eq_zero hK hdem
            unfold need at hle1; omega
          omega
        -- |Anc F L| ≤ 6 (hoogstens 5 lijnen door Pi + hoogstens 1 lijn {u1, u2})!
        have hAnc6 : (Anc F L).card ≤ 6 := by
          set Ahit := (Anc F L).filter (fun N => ¬ Disjoint N (Pi F L))
          set Amiss := (Anc F L).filter (fun N => Disjoint N (Pi F L))
          have hsp : Amiss.card + Ahit.card = (Anc F L).card :=
            card_filter_add_card_filter_not (s := Anc F L) (fun N => Disjoint N (Pi F L))
          have hAhit5 : Ahit.card ≤ 5 := by
            have hcov : Ahit ⊆ (Pi F L).biUnion (fun x => thru (Anc F L) x) := fun N hN => by
              obtain ⟨x, hxN, hxPi⟩ := not_disjoint_iff.1 (mem_filter.1 hN).2
              exact mem_biUnion.2 ⟨x, hxPi, mem_thru.2 ⟨(mem_filter.1 hN).1, hxN⟩⟩
            have h1 := (card_le_card hcov).trans card_biUnion_le
            have h2 : ∑ x ∈ Pi F L, (thru (Anc F L) x).card = 5 := by
              rw [sum_congr rfl hPi_anc1, sum_const, hPi5]; simp
            omega
          have hAmiss1 : Amiss.card ≤ 1 := by
            rw [card_le_one]; intro M hM N hN
            have hMsub : M \ L ⊆ {u1, u2} := fun z hz => by
              rw [← hRemEq]; exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩,
                disjoint_left.1 (mem_filter.1 hM).2 (mem_sdiff.1 hz).1⟩
            have hNsub : N \ L ⊆ {u1, u2} := fun z hz => by
              rw [← hRemEq]; exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩,
                disjoint_left.1 (mem_filter.1 hN).2 (mem_sdiff.1 hz).1⟩
            have hMeq : M \ L = {u1, u2} := eq_of_subset_of_card_le hMsub
              (by rw [card_pair hu12]; exact (mem_filter.1 (mem_filter.1 hM).1).2.2.2)
            have hNeq : N \ L = {u1, u2} := eq_of_subset_of_card_le hNsub
              (by rw [card_pair hu12]; exact (mem_filter.1 (mem_filter.1 hN).1).2.2.2)
            exact g.eq (mem_filter.1 (mem_filter.1 hM).1).1 (mem_filter.1 (mem_filter.1 hN).1).1 hu12
              (mem_sdiff.1 (hMeq ▸ mem_insert_self _ _)).1
              (mem_sdiff.1 (hMeq ▸ mem_insert_of_mem (mem_singleton_self _))).1
              (mem_sdiff.1 (hNeq ▸ mem_insert_self _ _)).1
              (mem_sdiff.1 (hNeq ▸ mem_insert_of_mem (mem_singleton_self _))).1
          omega
        -- Dubbele telling op Anc: ∑ x ∈ univ \ L, anc_deg(x) = 2 * |Anc| ≤ 12, dus anc_deg(u1)+anc_deg(u2) ≤ 7!
        have hsum_u12 : (thru (Anc F L) u1).card + (thru (Anc F L) u2).card ≤ 7 := by
          have hdc : ∑ x ∈ univ \ L, (thru (Anc F L) x).card = ∑ N ∈ Anc F L, (N \ L).card := by
            have h1 : ∀ x ∈ univ \ L, (thru (Anc F L) x).card = ∑ N ∈ Anc F L, if x ∈ N then 1 else 0 :=
              fun x _ => by rw [thru, card_filter]
            have h2 : ∀ N ∈ Anc F L, (N \ L).card = ∑ x ∈ univ \ L, if x ∈ N then 1 else 0 := by
              intro N _; rw [← card_filter]; congr 1; ext x; simp [and_comm]
            rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
          have hrhs : ∑ N ∈ Anc F L, (N \ L).card = 2 * (Anc F L).card := by
            have h2 : ∀ N ∈ Anc F L, (N \ L).card = 2 := fun N hNA => by
              have hNH : N ∈ Hp F L := mem_filter.2 ⟨(mem_filter.1 hNA).1, Or.inr (mem_filter.1 hNA).2.2.2⟩
              obtain ⟨x, hx⟩ := card_pos.1 (by have := (mem_filter.1 hNA).2.2.2; omega : 0 < (N \ L).card)
              exact d6_all_pairs g h6 (hD6_eq.symm ▸ mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hx).2⟩)
                hNH (mem_filter.1 hNA).2.1 (mem_sdiff.1 hx).1
            rw [sum_congr rfl h2, sum_const]; simp [mul_comm]
          rw [← sum_sdiff hPi_sub, hRemEq, sum_pair hu12, sum_congr rfl hPi_anc1, sum_const, hPi5] at hdc
          have hdc' : (thru (Anc F L) u1).card + (thru (Anc F L) u2).card + 5 = 2 * (Anc F L).card := by
            simpa [hrhs] using hdc
          omega
        -- Kies u_keep ∈ {u1, u2} met anc_deg(u_keep) ≤ 3 (dus o(u_keep) ≥ 3), koppel aan p1 ∈ Pi,
        -- en neem een 2-matching op Pi \ {p1} (4 punten met δ ≥ 2)!
        have hex_uk : ∃ uk ∈ ({u1, u2} : Finset P), 3 ≤ o F L uk := by
          by_cases h1 : (thru (Anc F L) u1).card ≤ 3
          · have hdeg6 := (mem_filter.1 (hD6_eq.symm ▸ hu1X)).2
            exact ⟨u1, mem_insert_self _ _, by omega⟩
          · have h2 : (thru (Anc F L) u2).card ≤ 3 := by omega
            have hdeg6 := (mem_filter.1 (hD6_eq.symm ▸ hu2X)).2
            exact ⟨u2, mem_insert_of_mem (mem_singleton_self _), by omega⟩
        obtain ⟨uk, huk12, huk_o3⟩ := hex_uk
        have hukX : uk ∈ univ \ L := by
          rcases mem_insert.1 huk12 with rfl | h
          · exact hu1X
          · rw [mem_singleton.1 h]; exact hu2X
        have huk_nPi : uk ∉ Pi F L := by
          rcases mem_insert.1 huk12 with rfl | h
          · exact hu1nPi
          · rw [mem_singleton.1 h]; exact hu2nPi
        -- uk heeft minstens 1 buur p1 ∈ Pi F L in Out F L (want hoogstens 1 ander punt in {u1, u2}!).
        have hnb_Pi_pos : 0 < ((Pi F L).filter (fun p => ({uk, p} : Line) ∈ Out F L)).card := by
          have hcov : (univ \ L).filter (fun y => ({uk, y} : Line) ∈ Out F L) ⊆
              (Pi F L).filter (fun p => ({uk, p} : Line) ∈ Out F L) ∪ ((univ \ L) \ Pi F L) := by
            intro y hy; by_cases hyPi : y ∈ Pi F L
            · exact mem_union_left _ (mem_filter.2 ⟨hyPi, (mem_filter.1 hy).2⟩)
            · exact mem_union_right _ (mem_sdiff.2 ⟨(mem_filter.1 hy).1, hyPi⟩)
          have hle := (card_le_card hcov).trans (card_union_le _ _)
          rw [ho_eq_nb uk hukX, hrem2] at hle
          omega
        obtain ⟨p1, hp1⟩ := card_pos.1 hnb_Pi_pos
        obtain ⟨hp1Pi, he1O⟩ := mem_filter.1 hp1
        have huk_p1 : uk ≠ p1 := fun e => huk_nPi (e ▸ hp1Pi)
        -- Op R := (Pi F L).erase p1 (grootte 4) heeft elk punt graad ≥ 2 in Out[R]!
        set R := (Pi F L).erase p1
        have hR4 : R.card = 4 := by rw [card_erase_of_mem hp1Pi, hPi5]
        have hR_deg2 : ∀ x ∈ R, 2 ≤ (R.filter (fun y => ({x, y} : Line) ∈ Out F L)).card := by
          intro x hxR
          have hxPi := mem_of_mem_erase hxR
          have hR_sub : R ⊆ univ \ L := (erase_subset _ _).trans hPi_sub
          have hrem3 : ((univ \ L) \ R).card = 3 := by rw [card_sdiff_of_subset hR_sub, hseven, hR4]
          have hcov : (univ \ L).filter (fun y => ({x, y} : Line) ∈ Out F L) ⊆
              R.filter (fun y => ({x, y} : Line) ∈ Out F L) ∪ ((univ \ L) \ R) := by
            intro y hy; by_cases hyR : y ∈ R
            · exact mem_union_left _ (mem_filter.2 ⟨hyR, (mem_filter.1 hy).2⟩)
            · exact mem_union_right _ (mem_sdiff.2 ⟨(mem_filter.1 hy).1, hyR⟩)
          have hle := (card_le_card hcov).trans (card_union_le _ _)
          rw [ho_eq_nb x (hPi_sub hxPi), hrem3] at hle
          have := ho5 x hxPi; omega
        -- 4-puntengraaf met minimumgraad ≥ 2 bevat een 2-matching!
        obtain ⟨a, haR⟩ := card_pos.1 (by omega : 0 < R.card)
        obtain ⟨b, hb⟩ := card_pos.1 (by have := hR_deg2 a haR; omega :
          0 < (R.filter (fun y => ({a, y} : Line) ∈ Out F L)).card)
        obtain ⟨hbR, habO⟩ := mem_filter.1 hb
        have hab : a ≠ b := fun e => by rw [e] at habO; have := g.size {b, b} (mem_filter.1 habO).1; simp at this
        have hrem_ab : (R \ {a, b}).card = 2 := by
          have hsub : ({a, b} : Finset P) ⊆ R := fun z hz => by
            rcases mem_insert.1 hz with rfl | hz; exact haR; rw [mem_singleton.1 hz]; exact hbR
          rw [card_sdiff_of_subset hsub, hR4, card_pair hab]
        obtain ⟨c, d, hcd, hRcd⟩ := card_eq_two.1 hrem_ab
        have hcR : c ∈ R := (mem_sdiff.1 (hRcd ▸ mem_insert_self _ _)).1
        have hdR : d ∈ R := (mem_sdiff.1 (hRcd ▸ mem_insert_of_mem (mem_singleton_self _))).1
        have hcnab : c ∉ ({a, b} : Finset P) := (mem_sdiff.1 (hRcd ▸ mem_insert_self _ _)).2
        have hdnab : d ∉ ({a, b} : Finset P) := (mem_sdiff.1 (hRcd ▸ mem_insert_of_mem (mem_singleton_self _))).2
        have hca : c ≠ a := fun e => hcnab (e ▸ mem_insert_self _ _)
        have hcb : c ≠ b := fun e => hcnab (e ▸ mem_insert_of_mem (mem_singleton_self _))
        have hda : d ≠ a := fun e => hdnab (e ▸ mem_insert_self _ _)
        have hdb : d ≠ b := fun e => hdnab (e ▸ mem_insert_of_mem (mem_singleton_self _))
        have hReq4 : R = {a, b, c, d} := by
          ext z; constructor
          · intro hz
            by_cases hzab : z ∈ ({a, b} : Finset P)
            · rcases mem_insert.1 hzab with rfl | hzab
              · exact mem_insert_self _ _
              · rw [mem_singleton.1 hzab]; exact mem_insert_of_mem (mem_insert_self _ _)
            · exact mem_insert_of_mem (mem_insert_of_mem (hRcd ▸ mem_sdiff.2 ⟨hz, hzab⟩))
          · intro hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have hfinish5 : ∀ {x1 y1 x2 y2 : P}, x1 ∈ R → y1 ∈ R → x2 ∈ R → y2 ∈ R →
            x1 ≠ y1 → x1 ≠ x2 → x1 ≠ y2 → y1 ≠ x2 → y1 ≠ y2 → x2 ≠ y2 →
            R = {x1, y1, x2, y2} →
            ({x1, y1} : Line) ∈ Out F L → ({x2, y2} : Line) ∈ Out F L →
            EFL13Completion.Colorable F := by
          intro x1 y1 x2 y2 hx1R hy1R hx2R hy2R h1 h2 h3 h4 h5 h6' hReq he2O he3O
          have hdisj_uk : ∀ z ∈ R, uk ≠ z ∧ p1 ≠ z := fun z hz =>
            ⟨fun e => huk_nPi (e ▸ mem_of_mem_erase hz), (ne_of_mem_erase hz).symm⟩
          have d12 : Disjoint ({uk, p1} : Line) {x1, y1} :=
            disj_pair (hdisj_uk x1 hx1R).1 (hdisj_uk y1 hy1R).1 (hdisj_uk x1 hx1R).2 (hdisj_uk y1 hy1R).2
          have d13 : Disjoint ({uk, p1} : Line) {x2, y2} :=
            disj_pair (hdisj_uk x2 hx2R).1 (hdisj_uk y2 hy2R).1 (hdisj_uk x2 hx2R).2 (hdisj_uk y2 hy2R).2
          have d23 : Disjoint ({x1, y1} : Line) {x2, y2} := disj_pair h2 h3 h4 h5
          have hne12 : ({uk, p1} : Line) ≠ {x1, y1} := fun h =>
            disjoint_left.1 d12 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
          have hne13 : ({uk, p1} : Line) ≠ {x2, y2} := fun h =>
            disjoint_left.1 d13 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
          have hne23 : ({x1, y1} : Line) ≠ {x2, y2} := fun h =>
            disjoint_left.1 d23 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
          refine k7_colorable_of_m0_ge2 g hL h6 hK hu hu5 hd7 {{uk, p1}, {x1, y1}, {x2, y2}} ?_
            (match_three d12 d13 d23) ?_ (Or.inl ?_)
          · intro M hM; simp only [mem_insert, mem_singleton] at hM
            rcases hM with rfl | rfl | rfl <;> assumption
          · intro z hzPi
            by_cases ez : z = p1
            · rw [ez]; exact ⟨{uk, p1}, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
            · have hzR : z ∈ R := mem_erase.2 ⟨ez, hzPi⟩
              rw [hReq] at hzR; simp only [mem_insert, mem_singleton] at hzR
              rcases hzR with hz | hz | hz | hz
              · rw [hz]; exact ⟨{x1, y1}, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩
              · rw [hz]; exact ⟨{x1, y1}, mem_insert_of_mem (mem_insert_self _ _), mem_insert_of_mem (mem_singleton_self _)⟩
              · rw [hz]; exact ⟨{x2, y2}, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), mem_insert_self _ _⟩
              · rw [hz]; exact ⟨{x2, y2}, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
                  mem_insert_of_mem (mem_singleton_self _)⟩
          · rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23]
        by_cases hcdO : ({c, d} : Line) ∈ Out F L
        · exact hfinish5 haR hbR hcR hdR hab hca.symm hda.symm hcb.symm hdb.symm hcd hReq4 habO hcdO
        · -- c en d hebben elk ≥ 2 buren in R \ {c, d} = {a, b}, dus {c, a}, {d, b} ∈ Out!
          have hNc_eq : R.filter (fun y => ({c, y} : Line) ∈ Out F L) = {a, b} := by
            apply eq_of_subset_of_card_le
            · intro y hy; obtain ⟨hyR, hcyO⟩ := mem_filter.1 hy
              by_contra hnot
              have hycd : y ∈ ({c, d} : Finset P) := hRcd ▸ mem_sdiff.2 ⟨hyR, hnot⟩
              rcases mem_insert.1 hycd with hyc | hycd
              · rw [hyc] at hcyO; have := g.size {c, c} (mem_filter.1 hcyO).1; simp at this
              · rw [mem_singleton.1 hycd] at hcyO; exact hcdO hcyO
            · rw [card_pair hab]; exact hR_deg2 c hcR
          have hNd_eq : R.filter (fun y => ({d, y} : Line) ∈ Out F L) = {a, b} := by
            apply eq_of_subset_of_card_le
            · intro y hy; obtain ⟨hyR, hdyO⟩ := mem_filter.1 hy
              by_contra hnot
              have hycd : y ∈ ({c, d} : Finset P) := hRcd ▸ mem_sdiff.2 ⟨hyR, hnot⟩
              rcases mem_insert.1 hycd with hyc | hycd
              · rw [hyc] at hdyO; exact hcdO ((pair_comm c d).symm ▸ hdyO)
              · rw [mem_singleton.1 hycd] at hdyO
                have := g.size {d, d} (mem_filter.1 hdyO).1; simp at this
            · rw [card_pair hab]; exact hR_deg2 d hdR
          have ha_in_c : a ∈ R.filter (fun y => ({c, y} : Line) ∈ Out F L) :=
            hNc_eq.symm ▸ mem_insert_self a {b}
          have hb_in_d : b ∈ R.filter (fun y => ({d, y} : Line) ∈ Out F L) :=
            hNd_eq.symm ▸ mem_insert_of_mem (mem_singleton_self b)
          have hcaO : ({c, a} : Line) ∈ Out F L := (mem_filter.1 ha_in_c).2
          have hdbO : ({d, b} : Line) ∈ Out F L := (mem_filter.1 hb_in_d).2
          exact hfinish5 hcR haR hdR hbR hca hcd hcb hda.symm hab hdb
            (by rw [hReq4]; ext q; simp only [mem_insert, mem_singleton, or_left_comm, or_comm]) hcaO hdbO
      -- Geval 4: |Pi| ≤ 4 en u ≤ 3!
      · have hPi4 : (Pi F L).card ≤ 4 := by have := pi_card_le_six g hL h6; omega
        obtain ⟨M0, hM0_out, hM0_match, hM0_pi⟩ :=
          exists_out_matching_cover_le4 g h6 (Pi F L) (filter_subset _ _) hPi4
            (fun x hx => pi_o_ge_four g h6 hx)
        have hOut6 : 6 ≤ (Out F L).card := by
          have h15 := anc_card_le_fifteen_of_u_pos g hL h6 hu
          have h21 := k7_anc_add_out g h6 hd7
          omega
        -- Out is geen ster (anders o(c) = 6, |Anc| = 15, een anker heeft r = 3, dus K ≥ 2)!
        have hno_star : ∀ c ∈ univ \ L, ∃ M ∈ Out F L, c ∉ M := by
          intro c hcX
          by_contra hall; push Not at hall
          have hle6 : (Out F L).card ≤ 6 := by
            have hsub : Out F L ⊆ thru (Out F L) c := fun M hM => mem_thru.2 ⟨hM, hall M hM⟩
            have hc := card_le_card hsub
            have hdeg6 := (mem_filter.1 (hD6_eq.symm ▸ hcX)).2
            unfold o at hdeg6; omega
          have hOut_eq6 : (Out F L).card = 6 := by omega
          have hAnc15 : (Anc F L).card = 15 := by have := k7_anc_add_out g h6 hd7; omega
          have ho6 : o F L c = 6 := by
            have hsub : Out F L ⊆ thru (Out F L) c := fun M hM => mem_thru.2 ⟨hM, hall M hM⟩
            have hc := card_le_card hsub
            have hdeg6 := (mem_filter.1 (hD6_eq.symm ▸ hcX)).2
            unfold o at hdeg6 ⊢; omega
          have hanc0 : (thru (Anc F L) c).card = 0 := by
            have hdeg6 := (mem_filter.1 (hD6_eq.symm ▸ hcX)).2; omega
          -- Omdat |Anc| = 15 en u ≥ 1 (≤ 5 ankers gebruikt), moet een anker a0 r(a0) = 3 hebben!
          have hex_r3 : ∃ a0 ∈ L, r F L a0 = 3 := by
            by_contra hno; push Not at hno
            set U := L.filter (fun a => 0 < r F L a)
            have hU5 : U.card ≤ 5 := by dsimp [U]; unfold u at hu; omega
            have hsum := anc_card_eq_sum_r g hL
            have hsumU : ∑ a ∈ L, r F L a = ∑ a ∈ U, r F L a := by
              have hsubU : U ⊆ L := filter_subset _ L
              rw [← sum_sdiff hsubU]
              have h0 : ∑ a ∈ L \ U, r F L a = 0 := sum_eq_zero (fun a ha => by
                by_contra hne; exact (mem_sdiff.1 ha).2 (mem_filter.2 ⟨(mem_sdiff.1 ha).1, by omega⟩))
              omega
            have hle := sum_le_card_nsmul U (r F L) 2 (fun a ha => by
              have h3 := r_le_three g h6 (mem_filter.1 ha).1
              have hne := hno a (mem_filter.1 ha).1; omega)
            have hle' : ∑ a ∈ U, r F L a ≤ U.card * 2 := by simpa using hle
            omega
          obtain ⟨a0, ha0L, hr3⟩ := hex_r3
          have hnc : ¬ covered F L a0 c := by
            rintro ⟨N, hNA, -, hcN⟩
            have : 1 ≤ (thru (Anc F L) c).card := card_pos.2 ⟨N, mem_thru.2 ⟨hNA, hcN⟩⟩
            omega
          have hdem : (a0, c) ∈ demand F L :=
            mem_filter.2 ⟨mem_product.2 ⟨ha0L, hcX⟩, show 0 < r F L a0 by omega, hnc⟩
          have hle1 := need_le_one_of_K_eq_zero hK hdem
          unfold need at hle1; omega
        -- Hulplemma: voor elke rand e1 ∈ Out F L bestaat een 2-matching in Out F L die e1 dekt!
        have hex_m2_cov : ∀ e1 ∈ Out F L, ∃ eA ∈ Out F L, ∃ eB ∈ Out F L,
            Disjoint eA eB ∧ e1 ⊆ eA ∪ eB := by
          intro e1 he1O
          by_cases hdisj_ex : ∃ e2 ∈ Out F L, Disjoint e1 e2
          · obtain ⟨e2, he2O, hd⟩ := hdisj_ex
            exact ⟨e1, he1O, e2, he2O, hd, subset_union_left⟩
          · push Not at hdisj_ex
            have he1_2 : e1.card = 2 := by
              obtain ⟨hF1, hd1⟩ := mem_filter.1 he1O
              have hsz := g.size e1 hF1
              obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < e1.card)
              have hxL : x ∉ L := disjoint_left.1 hd1 hx
              have hH1 : e1 ∈ Hp F L := mem_filter.2 ⟨hF1, Or.inr (by rw [sdiff_eq_self_of_disjoint hd1]; exact hsz)⟩
              have := d6_all_pairs g h6 (hD6_eq.symm ▸ mem_sdiff.2 ⟨mem_univ _, hxL⟩) hH1 (fun e => hxL (e ▸ hx)) hx
              rwa [out_sdiff he1O] at this
            obtain ⟨x1, x2, hx12, he1eq⟩ := card_eq_two.1 he1_2
            have hx1L : x1 ∉ L := disjoint_left.1 (mem_filter.1 he1O).2 (he1eq ▸ mem_insert_self _ _)
            have hx2L : x2 ∉ L := disjoint_left.1 (mem_filter.1 he1O).2 (he1eq ▸ mem_insert_of_mem (mem_singleton_self _))
            -- Elke rand in Out raakt {x1, x2}; uit hno_star bestaan randen eA (raakt x1, niet x2)
            -- en eB (raakt x2, niet x1).
            obtain ⟨eA, heAO, hx2nA⟩ := hno_star x2 (mem_sdiff.2 ⟨mem_univ _, hx2L⟩)
            obtain ⟨eB, heBO, hx1nB⟩ := hno_star x1 (mem_sdiff.2 ⟨mem_univ _, hx1L⟩)
            have hx1A : x1 ∈ eA := by
              obtain ⟨z, hz1, hzA⟩ := not_disjoint_iff.1 (hdisj_ex eA heAO)
              rw [he1eq] at hz1; rcases mem_insert.1 hz1 with rfl | hz1
              · exact hzA
              · rw [mem_singleton.1 hz1] at hzA; exact (hx2nA hzA).elim
            have hx2B : x2 ∈ eB := by
              obtain ⟨z, hz1, hzB⟩ := not_disjoint_iff.1 (hdisj_ex eB heBO)
              rw [he1eq] at hz1; rcases mem_insert.1 hz1 with rfl | hz1
              · exact (hx1nB hzB).elim
              · rw [mem_singleton.1 hz1] at hzB; exact hzB
            have hcov_AB : e1 ⊆ eA ∪ eB := by
              rw [he1eq]; intro z hz; rcases mem_insert.1 hz with rfl | hz
              · exact mem_union_left _ hx1A
              · rw [mem_singleton.1 hz]; exact mem_union_right _ hx2B
            by_cases hdAB : Disjoint eA eB
            · exact ⟨eA, heAO, eB, heBO, hdAB, hcov_AB⟩
            · -- eA en eB delen een 3e punt y0; er moet nog een rand buiten {e1, eA, eB} zijn (|Out| ≥ 6 > 3)!
              obtain ⟨y0, hy0A, hy0B⟩ := not_disjoint_iff.1 hdAB
              have hcard2_out : ∀ M ∈ Out F L, M.card = 2 := fun M hMO => by
                obtain ⟨hMF, hdM⟩ := mem_filter.1 hMO
                obtain ⟨z, hz⟩ := card_pos.1 (by have := g.size M hMF; omega : 0 < M.card)
                have hzL : z ∉ L := disjoint_left.1 hdM hz
                have hMH : M ∈ Hp F L := mem_filter.2 ⟨hMF, Or.inr (by rw [sdiff_eq_self_of_disjoint hdM]; exact g.size M hMF)⟩
                have := d6_all_pairs g h6 (hD6_eq.symm ▸ mem_sdiff.2 ⟨mem_univ _, hzL⟩) hMH (fun e => hzL (e ▸ hz)) hz
                rwa [out_sdiff hMO] at this
              have hy01 : y0 ≠ x1 := fun e => hx1nB (e ▸ hy0B)
              have hy02 : y0 ≠ x2 := fun e => hx2nA (e ▸ hy0A)
              have heAeq : eA = {x1, y0} := (eq_of_subset_of_card_le (by
                intro z hz; rcases mem_insert.1 hz with rfl | hz; exact hx1A
                rw [mem_singleton.1 hz]; exact hy0A) (by rw [hcard2_out eA heAO, card_pair hy01.symm])).symm
              have heBeq : eB = {x2, y0} := (eq_of_subset_of_card_le (by
                intro z hz; rcases mem_insert.1 hz with rfl | hz; exact hx2B
                rw [mem_singleton.1 hz]; exact hy0B) (by rw [hcard2_out eB heBO, card_pair hy02.symm])).symm
              have hsub3 : ({e1, eA, eB} : Finset Line).card ≤ 3 :=
                (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
              have hrem_pos : 0 < (Out F L \ {e1, eA, eB}).card := by
                have hsub : ({e1, eA, eB} : Finset Line) ⊆ Out F L := by
                  intro M hM; simp only [mem_insert, mem_singleton] at hM
                  rcases hM with rfl | rfl | rfl <;> assumption
                rw [card_sdiff_of_subset hsub]; omega
              obtain ⟨eC, heC⟩ := card_pos.1 hrem_pos
              obtain ⟨heCO, heCn3⟩ := mem_sdiff.1 heC
              have heC1 : eC ≠ e1 := fun h => heCn3 (h ▸ mem_insert_self _ _)
              have heCA : eC ≠ eA := fun h => heCn3 (h ▸ mem_insert_of_mem (mem_insert_self _ _))
              have heCB : eC ≠ eB := fun h => heCn3 (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
              have heC_2 := hcard2_out eC heCO
              obtain ⟨z, hz1, hzC⟩ := not_disjoint_iff.1 (hdisj_ex eC heCO)
              rw [he1eq] at hz1
              rcases mem_insert.1 hz1 with rfl | hz1
              · -- x1 ∈ eC; dan x2 ∉ eC (anders eC = e1) en y0 ∉ eC (anders eC = eA), dus Disjoint eC eB!
                have hx2nC : x2 ∉ eC := fun hx2C => heC1 (g.eq (mem_filter.1 heCO).1 (mem_filter.1 he1O).1
                  hx12 hzC hx2C (he1eq ▸ mem_insert_self _ _) (he1eq ▸ mem_insert_of_mem (mem_singleton_self _)))
                have hy0nC : y0 ∉ eC := fun hy0C => heCA (g.eq (mem_filter.1 heCO).1 (mem_filter.1 heAO).1
                  hy01.symm hzC hy0C hx1A hy0A)
                have hdCB : Disjoint eC eB := by
                  rw [heBeq, disjoint_right]; intro q hq; rcases mem_insert.1 hq with rfl | hq
                  · exact hx2nC
                  · rw [mem_singleton.1 hq]; exact hy0nC
                refine ⟨eC, heCO, eB, heBO, hdCB, ?_⟩
                rw [he1eq]; intro q hq; rcases mem_insert.1 hq with rfl | hq
                · exact mem_union_left _ hzC
                · rw [mem_singleton.1 hq]; exact mem_union_right _ hx2B
              · rw [mem_singleton.1 hz1] at hzC
                have hx1nC : x1 ∉ eC := fun hx1C => heC1 (g.eq (mem_filter.1 heCO).1 (mem_filter.1 he1O).1
                  hx12 hx1C hzC (he1eq ▸ mem_insert_self _ _) (he1eq ▸ mem_insert_of_mem (mem_singleton_self _)))
                have hy0nC : y0 ∉ eC := fun hy0C => heCB (g.eq (mem_filter.1 heCO).1 (mem_filter.1 heBO).1
                  hy02.symm hzC hy0C hx2B hy0B)
                have hdAC : Disjoint eA eC := by
                  rw [heAeq, disjoint_left]; intro q hq; rcases mem_insert.1 hq with rfl | hq
                  · exact hx1nC
                  · rw [mem_singleton.1 hq]; exact hy0nC
                refine ⟨eA, heAO, eC, heCO, hdAC, ?_⟩
                rw [he1eq]; intro q hq; rcases mem_insert.1 hq with rfl | hq
                · exact mem_union_left _ hx1A
                · rw [mem_singleton.1 hq]; exact mem_union_right _ hzC
        -- Nu splitsen op M0.card ∈ {0, 1, 2, 3}:
        have hM0_le3 : M0.card ≤ 3 := by
          have hpd : (M0 : Set Line).PairwiseDisjoint id := fun A hA B hB hne => hM0_match A hA B hB hne
          have hsub : M0.biUnion id ⊆ univ \ L := fun z hz => by
            obtain ⟨M, hM, hzM⟩ := mem_biUnion.1 hz
            exact mem_sdiff.2 ⟨mem_univ _, disjoint_left.1 (mem_filter.1 (hM0_out hM)).2 hzM⟩
          have hc := card_le_card hsub
          rw [card_biUnion hpd, hseven] at hc
          simp only [id_eq] at hc
          have hlow : M0.card * 2 ≤ ∑ M ∈ M0, M.card :=
            card_nsmul_le_sum M0 Finset.card 2 (fun M hM => g.size M (mem_filter.1 (hM0_out hM)).1)
          omega
        have hcases : M0.card = 0 ∨ M0.card = 1 ∨ M0.card = 2 ∨ M0.card = 3 := by omega
        rcases hcases with h0 | h1 | h2 | h3
        · obtain ⟨e1, he1O⟩ := card_pos.1 (by omega : 0 < (Out F L).card)
          obtain ⟨eA, heAO, eB, heBO, hdAB, -⟩ := hex_m2_cov e1 he1O
          have hneAB : eA ≠ eB := fun h => by
            obtain ⟨z, hz⟩ := card_pos.1 (by have := g.size eA (mem_filter.1 heAO).1; omega : 0 < eA.card)
            exact disjoint_left.1 hdAB hz (h ▸ hz)
          have hPi0 : Pi F L = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro x hx
            obtain ⟨M, hM, -⟩ := hM0_pi x hx; rw [card_eq_zero.1 h0] at hM; exact notMem_empty _ hM
          refine k7_colorable_of_m0_ge2 g hL h6 hK hu hu5 hd7 {eA, eB} ?_ (match_two hdAB)
            (fun x hx => by rw [hPi0] at hx; exact (notMem_empty _ hx).elim)
            (Or.inr ⟨card_pair hneAB, hu3⟩)
          intro M hM; rcases mem_insert.1 hM with rfl | hM; exact heAO; rw [mem_singleton.1 hM]; exact heBO
        · obtain ⟨e1, he1Eq⟩ := card_eq_one.1 h1
          have he1O : e1 ∈ Out F L := hM0_out (he1Eq ▸ mem_singleton_self _)
          obtain ⟨eA, heAO, eB, heBO, hdAB, hcov1⟩ := hex_m2_cov e1 he1O
          have hneAB : eA ≠ eB := fun h => by
            obtain ⟨z, hz⟩ := card_pos.1 (by have := g.size eA (mem_filter.1 heAO).1; omega : 0 < eA.card)
            exact disjoint_left.1 hdAB hz (h ▸ hz)
          refine k7_colorable_of_m0_ge2 g hL h6 hK hu hu5 hd7 {eA, eB} ?_ (match_two hdAB) ?_
            (Or.inr ⟨card_pair hneAB, hu3⟩)
          · intro M hM; rcases mem_insert.1 hM with rfl | hM; exact heAO; rw [mem_singleton.1 hM]; exact heBO
          · intro x hxPi
            obtain ⟨M, hM, hxM⟩ := hM0_pi x hxPi
            have hMe1 : M = e1 := mem_singleton.1 (he1Eq ▸ hM)
            rcases mem_union.1 (hcov1 (hMe1 ▸ hxM)) with hA | hB
            · exact ⟨eA, mem_insert_self _ _, hA⟩
            · exact ⟨eB, mem_insert_of_mem (mem_singleton_self _), hB⟩
        · exact k7_colorable_of_m0_ge2 g hL h6 hK hu hu5 hd7 M0 hM0_out hM0_match hM0_pi (Or.inr ⟨h2, hu3⟩)
        · exact k7_colorable_of_m0_ge2 g hL h6 hK hu hu5 hd7 M0 hM0_out hM0_match hM0_pi (Or.inl h3)

end K7Case


end EFL13C1Census
