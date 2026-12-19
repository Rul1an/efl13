module
public import EFL13.R6.K0Census
@[expose] public section

/-!
# Universele budget-1 zware-lijnstelling voor rang 6 met `u F L ≥ 1`

Antigravity — Gemini 4 Neon (Extra High), 7 december 2026. Privé.

Voor elke lineaire ruimte `F` op `Fin 13` met een 6-lijn `L ∈ F` en minstens één ongebruikt
anker (`0 < u F L`) geldt zonder enumeratie of `K = 0`-aanname:

* `heavy1_card_le_of_u_pos`: het aantal lijnen in `ph1 F L {L}` met minstens 11 conflicten in
  `ph1 F L {L}` is hoogstens `11`.
* `heavy_of_budget_one`: voor elke deelkleuring `f` op `fixed ∋ L` met hoogstens één kleur
  `γ ≠ 0` (`∀ M ∈ fixed, f M = 0 ∨ f M = γ`) geldt `wt6 ≤ 1`, zodat de volledige
  zware-lijnvoorwaarde van `LL.rule6h` onvoorwaardelijk voldaan is (`1 + 10 = 11 < 12`).
-/

namespace EFL13C1Census
open Finset LL EFL13C9Census EFL13K0Census

section Heavy1
variable {F : Finset Line} {L : Line}

/-- Bij `0 < u F L` en `L.card = 6` zijn er hoogstens 15 verankerde lijnen. -/
theorem anc_card_le_fifteen_of_u_pos (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hu : 0 < u F L) : (Anc F L).card ≤ 15 := by
  rw [anc_card_eq_sum_r g hL]
  set U := L.filter (fun a => 0 < r F L a)
  have hU5 : U.card ≤ 5 := by dsimp [U]; unfold u at hu; omega
  have hzero : ∀ a ∈ L \ U, r F L a = 0 := by
    intro a ha
    have haL := (mem_sdiff.1 ha).1
    have hnot := (mem_sdiff.1 ha).2
    by_contra hpos
    exact hnot (mem_filter.2 ⟨haL, by omega⟩)
  have hsum : ∑ a ∈ L, r F L a = ∑ a ∈ U, r F L a := by
    have hsub : U ⊆ L := filter_subset _ L
    rw [← sum_sdiff hsub]
    have h0 : ∑ a ∈ L \ U, r F L a = 0 := sum_eq_zero hzero
    omega
  rw [hsum]
  have hle := sum_le_card_nsmul U (r F L) 3 (fun a ha => r_le_three g h6 (mem_filter.1 ha).1)
  have hle' : ∑ a ∈ U, r F L a ≤ U.card * 3 := by simpa using hle
  omega

/-- Een buitenpunt met precies 5 basislijnen ligt op hoogstens één basislijn met ≥ 3 buitenpunten. -/
theorem thru_B3_le_one_of_deg5 (g : Space F) (h6 : L.card = 6) {y : P} (hy : y ∉ L)
    (hdeg : (thru (ph1 F L {L}) y).card = 5) :
    (thru ((ph1 F L {L}).filter (fun N => 3 ≤ (N \ L).card)) y).card ≤ 1 := by
  set B := ph1 F L {L}
  set B3 := B.filter (fun N => 3 ≤ (N \ L).card)
  set T := thru B y
  set T3 := T.filter (fun N => 3 ≤ (N \ L).card)
  have hT3_eq : thru B3 y = T3 := by
    ext N; simp only [thru, B3, T, T3, mem_filter]; tauto
  rw [hT3_eq]
  have hsum : ∑ N ∈ T, ((N \ L).erase y).card ≤ 6 := thru_base_sum_le g h6 hy
  have hsplit : T3.card + (T.filter (fun N => ¬ 3 ≤ (N \ L).card)).card = T.card :=
    card_filter_add_card_filter_not (s := T) (fun N => 3 ≤ (N \ L).card)
  have hlow : 2 * T3.card + (T.filter (fun N => ¬ 3 ≤ (N \ L).card)).card ≤
      ∑ N ∈ T, ((N \ L).erase y).card := by
    rw [← sum_filter_add_sum_filter_not T (fun N => 3 ≤ (N \ L).card)]
    apply Nat.add_le_add
    · have h := card_nsmul_le_sum T3 (fun N => ((N \ L).erase y).card) 2 (fun N hN => by
        have hNT := (mem_filter.1 hN).1
        have h3 := (mem_filter.1 hN).2
        rw [card_erase_of_mem (mem_sdiff.2 ⟨(mem_thru.1 hNT).2, hy⟩)]; omega)
      simpa [mul_comm] using h
    · have h := card_nsmul_le_sum (T.filter (fun N => ¬ 3 ≤ (N \ L).card))
        (fun N => ((N \ L).erase y).card) 1 (fun N hN => by
          have hNT := (mem_filter.1 hN).1
          have h2 := (mem_ph1_base (mem_thru.1 hNT).1).2.2.1
          rw [card_erase_of_mem (mem_sdiff.2 ⟨(mem_thru.1 hNT).2, hy⟩)]; omega)
      simpa using h
  have hT5 : T.card = 5 := hdeg
  omega

/-- Een 11-zware lijn `M ∈ B2` heeft buitenpunten in `S6 ∪ S5` en raakt `S6`. -/
theorem heavy1_B2_endpoints (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {M : Line} (hM : M ∈ ph1 F L {L}) (h2 : (M \ L).card = 2)
    (h11 : 11 ≤ ((ph1 F L {L}).filter (Conf M)).card) :
    ¬ Disjoint (M \ L) ((univ \ L).filter (fun x => (thru (ph1 F L {L}) x).card = 6)) ∧
    M \ L ⊆ ((univ \ L).filter (fun x => (thru (ph1 F L {L}) x).card = 6)) ∪
            ((univ \ L).filter (fun x => (thru (ph1 F L {L}) x).card = 5)) := by
  classical
  set B := ph1 F L {L}
  set S6 := (univ \ L).filter (fun x => (thru B x).card = 6)
  set S5 := (univ \ L).filter (fun x => (thru B x).card = 5)
  have hMA : M ∈ Anc F L := anc_of_ph1_card2 hM h2
  obtain ⟨hMF, hML, hmeetL, -⟩ := mem_filter.1 hMA
  obtain ⟨a, haM, haL⟩ := not_disjoint_iff.1 hmeetL
  obtain ⟨u, v, huv, hMLuv⟩ := card_eq_two.1 h2
  have huM : u ∈ M := (mem_sdiff.1 (hMLuv ▸ mem_insert_self u {v})).1
  have huL : u ∉ L := (mem_sdiff.1 (hMLuv ▸ mem_insert_self u {v})).2
  have hvM : v ∈ M := (mem_sdiff.1 (hMLuv ▸ mem_insert_of_mem (mem_singleton_self v))).1
  have hvL : v ∉ L := (mem_sdiff.1 (hMLuv ▸ mem_insert_of_mem (mem_singleton_self v))).2
  have hMsub : M ⊆ ({a, u, v} : Finset P) := by
    intro z hz
    by_cases hzL : z ∈ L
    · have hm1 := meet_le g hL hMF hML
      have eza := card_le_one.1 hm1 z (mem_inter.2 ⟨hz, hzL⟩) a (mem_inter.2 ⟨haM, haL⟩)
      rw [eza]; exact mem_insert_self _ _
    · have hzuv : z ∈ ({u, v} : Finset P) := hMLuv ▸ mem_sdiff.2 ⟨hz, hzL⟩
      exact mem_insert_of_mem hzuv
  have hconf_sub : B.filter (Conf M) ⊆
      ((thru (Anc F L) a).erase M) ∪ ((thru B u).erase M) ∪ ((thru B v).erase M) := by
    intro N hN
    obtain ⟨hNB, hne, hmeet⟩ := mem_filter.1 hN
    obtain ⟨z, hzM, hzN⟩ := not_disjoint_iff.1 hmeet
    have hz3 := hMsub hzM
    simp only [mem_insert, mem_singleton] at hz3
    rcases hz3 with rfl | rfl | rfl
    · have hNA : N ∈ Anc F L := by
        obtain ⟨hNF, hNL, hNge, -⟩ := mem_ph1_base hNB
        exact mem_filter.2 ⟨hNF, hNL, not_disjoint_iff.2 ⟨z, hzN, haL⟩, hNge⟩
      exact mem_union_left _ (mem_union_left _ (mem_erase.2 ⟨hne.symm, mem_thru.2 ⟨hNA, hzN⟩⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_erase.2 ⟨hne.symm, mem_thru.2 ⟨hNB, hzN⟩⟩))
    · exact mem_union_right _ (mem_erase.2 ⟨hne.symm, mem_thru.2 ⟨hNB, hzN⟩⟩)
  have hca : ((thru (Anc F L) a).erase M).card ≤ 2 := by
    rw [card_erase_of_mem (mem_thru.2 ⟨hMA, haM⟩)]
    have := r_le_three g h6 haL
    unfold r at this
    omega
  have hcu : ((thru B u).erase M).card = (thru B u).card - 1 :=
    card_erase_of_mem (mem_thru.2 ⟨hM, huM⟩)
  have hcv : ((thru B v).erase M).card = (thru B v).card - 1 :=
    card_erase_of_mem (mem_thru.2 ⟨hM, hvM⟩)
  have htu : (thru B u).card ≤ 6 := thru_base_card_le g h6 huL
  have htv : (thru B v).card ≤ 6 := thru_base_card_le g h6 hvL
  have htot := (card_le_card hconf_sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have h11' : 11 ≤ (B.filter (Conf M)).card := h11
  have hsum11 : 11 ≤ (thru B u).card + (thru B v).card := by omega
  constructor
  · rw [not_disjoint_iff]
    by_cases hu6 : (thru B u).card = 6
    · exact ⟨u, hMLuv ▸ mem_insert_self _ _, mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, huL⟩, hu6⟩⟩
    · have hv6 : (thru B v).card = 6 := by omega
      exact ⟨v, hMLuv ▸ mem_insert_of_mem (mem_singleton_self _),
        mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hvL⟩, hv6⟩⟩
  · intro z hz
    rw [hMLuv] at hz
    rcases mem_insert.1 hz with hzu | hz
    · rw [hzu]
      by_cases hu6 : (thru B u).card = 6
      · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, huL⟩, hu6⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, huL⟩, by omega⟩)
    · rw [mem_singleton.1 hz]
      by_cases hv6 : (thru B v).card = 6
      · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hvL⟩, hv6⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hvL⟩, by omega⟩)

/-- **Hoofdstelling (budget-1 zware-lijnen bij `u ≥ 1`).**
In elke lineaire ruimte op 13 punten met een 6-lijn `L ∈ F` en `0 < u F L` hebben hoogstens
`11` lijnen van `ph1 F L {L}` minstens `11` buren in `ph1 F L {L}`. -/
theorem heavy1_card_le_of_u_pos (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hu : 0 < u F L) :
    ((ph1 F L {L}).filter (fun M => 11 ≤ ((ph1 F L {L}).filter (Conf M)).card)).card ≤ 11 := by
  classical
  set B := ph1 F L {L}
  set H1 := B.filter (fun M => 11 ≤ (B.filter (Conf M)).card)
  set B2 := B.filter (fun N => (N \ L).card = 2)
  set B3 := B.filter (fun N => 3 ≤ (N \ L).card)
  have hpb : B2.card + 3 * B3.card ≤ 21 := base_pair_budget g h6
  have hBpart : B ⊆ B2 ∪ B3 := by
    intro N hN
    have h2 := (mem_ph1_base hN).2.2.1
    by_cases e : (N \ L).card = 2
    · exact mem_union_left _ (mem_filter.2 ⟨hN, e⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hN, by omega⟩)
  by_cases h5 : 5 ≤ B3.card
  · have hB11 : B.card ≤ 11 := by
      have := (card_le_card hBpart).trans (card_union_le _ _); omega
    have hH1 : H1 = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro M hM
      obtain ⟨hMB, h11⟩ := mem_filter.1 hM
      have hsub : B.filter (Conf M) ⊆ B.erase M := fun N hN =>
        mem_erase.2 ⟨(mem_filter.1 hN).2.1.symm, (mem_filter.1 hN).1⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem hMB] at hc
      omega
    rw [hH1]; simp
  · have hB3_le4 : B3.card ≤ 4 := by omega
    have hB2_le15 : B2.card ≤ 15 := by
      have hsub : B2 ⊆ Anc F L := fun N hN =>
        anc_of_ph1_card2 (mem_filter.1 hN).1 (mem_filter.1 hN).2
      exact (card_le_card hsub).trans (anc_card_le_fifteen_of_u_pos g hL h6 hu)
    set S6 := (univ \ L).filter (fun x => (thru B x).card = 6)
    set S5 := (univ \ L).filter (fun x => (thru B x).card = 5)
    set B2_hit := B2.filter (fun M => ¬ Disjoint (M \ L) S6)
    set B2_in := B2.filter (fun M => M \ L ⊆ S6)
    set B2_out := B2.filter (fun M => Disjoint (M \ L) S6)
    have hS6_le4 : S6.card ≤ 4 := S6_card_le_four g h6
    have hB2_split : B2_out.card + B2_hit.card = B2.card :=
      card_filter_add_card_filter_not (s := B2) (fun M => Disjoint (M \ L) S6)
    -- Injectiviteit van M ↦ M \ L op B2_in ⊆ S6.powersetCard 2:
    have hB2in_le : B2_in.card ≤ S6.card.choose 2 := by
      have hinj : B2_in.card ≤ (S6.powersetCard 2).card := by
        apply card_le_card_of_injOn (fun M => M \ L)
        · intro M hM
          exact mem_powersetCard.2 ⟨(mem_filter.1 hM).2, (mem_filter.1 (mem_filter.1 hM).1).2⟩
        · intro M hM N hN heq
          have hMB := (mem_filter.1 (mem_filter.1 hM).1).1
          have hNB := (mem_filter.1 (mem_filter.1 hN).1).1
          have h2 := (mem_filter.1 (mem_filter.1 hM).1).2
          obtain ⟨u, v, huv, hMLuv⟩ := card_eq_two.1 h2
          have huM : u ∈ M := (mem_sdiff.1 (hMLuv ▸ mem_insert_self u {v})).1
          have hvM : v ∈ M := (mem_sdiff.1 (hMLuv ▸ mem_insert_of_mem (mem_singleton_self v))).1
          have hNLuv : N \ L = {u, v} := heq.symm.trans hMLuv
          have huN : u ∈ N := (mem_sdiff.1 (hNLuv ▸ mem_insert_self u {v})).1
          have hvN : v ∈ N := (mem_sdiff.1 (hNLuv ▸ mem_insert_of_mem (mem_singleton_self v))).1
          exact g.eq (mem_ph1_base hMB).1 (mem_ph1_base hNB).1 huv huM hvM huN hvN
      rwa [card_powersetCard] at hinj
    -- Ondergrens op B2_hit: 6 * S6.card ≤ B2_hit.card + S6.card.choose 2.
    have hB2hit_ge : 6 * S6.card ≤ B2_hit.card + S6.card.choose 2 := by
      have hthru_eq : ∀ x ∈ S6, (thru B2_hit x).card = 6 := by
        intro x hx
        have hxL : x ∉ L := (mem_sdiff.1 (mem_filter.1 hx).1).2
        have hdeg : (thru B x).card = 6 := (mem_filter.1 hx).2
        have heq : thru B2_hit x = thru B x := by
          ext N
          simp only [thru, B2_hit, B2, mem_filter]
          constructor
          · rintro ⟨⟨⟨hNB, -⟩, -⟩, hxN⟩; exact ⟨hNB, hxN⟩
          · rintro ⟨hNB, hxN⟩
            have hge2 := (mem_ph1_base hNB).2.2.1
            have h2 : (N \ L).card = 2 := by
              by_contra hne
              exact not_mem_of_thru_six g h6 hxL hdeg hNB (by omega) hxN
            exact ⟨⟨⟨hNB, h2⟩, not_disjoint_iff.2 ⟨x, mem_sdiff.2 ⟨hxN, hxL⟩, hx⟩⟩, hxN⟩
        rw [heq, hdeg]
      have hdc : ∑ x ∈ S6, (thru B2_hit x).card = ∑ M ∈ B2_hit, ((M \ L) ∩ S6).card := by
        have h1 : ∀ x ∈ S6, (thru B2_hit x).card = ∑ M ∈ B2_hit, if x ∈ M \ L then 1 else 0 := by
          intro x hx
          have hxL : x ∉ L := (mem_sdiff.1 (mem_filter.1 hx).1).2
          rw [thru, card_filter]
          refine sum_congr rfl (fun M _ => ?_)
          simp [mem_sdiff, hxL]
        have h2 : ∀ M ∈ B2_hit, ((M \ L) ∩ S6).card = ∑ x ∈ S6, if x ∈ M \ L then 1 else 0 := by
          intro M _
          rw [← card_filter]
          congr 1; ext x; simp [and_comm]
        rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
      have hlhs : ∑ x ∈ S6, (thru B2_hit x).card = 6 * S6.card := by
        rw [sum_congr rfl hthru_eq, sum_const]; simp [mul_comm]
      have hB2in_sub : B2_in ⊆ B2_hit := by
        intro M hM
        obtain ⟨hMB2, hsub⟩ := mem_filter.1 hM
        have h2 := (mem_filter.1 hMB2).2
        obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < (M \ L).card)
        exact mem_filter.2 ⟨hMB2, not_disjoint_iff.2 ⟨x, hx, hsub hx⟩⟩
      have hrhs : ∑ M ∈ B2_hit, ((M \ L) ∩ S6).card ≤ B2_hit.card + B2_in.card := by
        rw [← sum_sdiff hB2in_sub]
        have h1 : ∑ M ∈ B2_in, ((M \ L) ∩ S6).card ≤ B2_in.card * 2 := by
          simpa using sum_le_card_nsmul B2_in (fun M => ((M \ L) ∩ S6).card) 2 (fun M hM => by
            have h2 := (mem_filter.1 (mem_filter.1 hM).1).2
            exact (card_le_card inter_subset_left).trans (by omega))
        have h2 : ∑ M ∈ B2_hit \ B2_in, ((M \ L) ∩ S6).card ≤ (B2_hit \ B2_in).card * 1 := by
          simpa using sum_le_card_nsmul (B2_hit \ B2_in) (fun M => ((M \ L) ∩ S6).card) 1
            (fun M hM => by
              obtain ⟨hMhit, hMnin⟩ := mem_sdiff.1 hM
              have hMB2 := (mem_filter.1 hMhit).1
              have h2 := (mem_filter.1 hMB2).2
              have hlt : ((M \ L) ∩ S6).card < (M \ L).card := by
                apply card_lt_card
                refine ⟨inter_subset_left, fun h => hMnin (mem_filter.2 ⟨hMB2,
                  fun z hz => (mem_inter.1 (h hz)).2⟩)⟩
              omega)
        rw [card_sdiff_of_subset hB2in_sub] at h2
        have hle := card_le_card hB2in_sub
        omega
      omega
    -- Bovenste grens op (H1 ∩ B2).card ≤ S6.card.choose 2 + S6.card * S5.card:
    have hH1_B2_le : (H1 ∩ B2).card ≤ S6.card.choose 2 + S6.card * S5.card := by
      set H_in := (H1 ∩ B2).filter (fun M => M \ L ⊆ S6)
      set H_cr := (H1 ∩ B2).filter (fun M => ¬ M \ L ⊆ S6)
      have hsp : H_in.card + H_cr.card = (H1 ∩ B2).card :=
        card_filter_add_card_filter_not (s := H1 ∩ B2) (fun M => M \ L ⊆ S6)
      have hHin_le : H_in.card ≤ B2_in.card := card_le_card (fun M hM =>
        mem_filter.2 ⟨(mem_inter.1 (mem_filter.1 hM).1).2, (mem_filter.1 hM).2⟩)
      have hHcr_le : H_cr.card ≤ (S6 ×ˢ S5).card := by
        apply countVia H_cr (S6 ×ˢ S5) (fun M p => p.1 ∈ M ∧ p.2 ∈ M)
        · intro M hM
          obtain ⟨hM12, hnsub⟩ := mem_filter.1 hM
          obtain ⟨hMH1, hMB2⟩ := mem_inter.1 hM12
          obtain ⟨hMB, h11⟩ := mem_filter.1 hMH1
          have h2 := (mem_filter.1 hMB2).2
          obtain ⟨hhit, hsub⟩ := heavy1_B2_endpoints g hL h6 hMB h2 h11
          obtain ⟨x, hxML, hxS6⟩ := not_disjoint_iff.1 hhit
          have hex_y : ∃ y ∈ M \ L, y ∉ S6 := by
            by_contra h; push Not at h; exact hnsub h
          obtain ⟨y, hyML, hyS6⟩ := hex_y
          have hyS5 : y ∈ S5 := by
            rcases mem_union.1 (hsub hyML) with h | h
            · exact absurd h hyS6
            · exact h
          exact ⟨(x, y), mem_product.2 ⟨hxS6, hyS5⟩, (mem_sdiff.1 hxML).1, (mem_sdiff.1 hyML).1⟩
        · intro M hM N hN p hp ⟨hp1M, hp2M⟩ ⟨hp1N, hp2N⟩
          have hp1 := (mem_filter.1 (mem_product.1 hp).1).2
          have hp2 := (mem_filter.1 (mem_product.1 hp).2).2
          have hne : p.1 ≠ p.2 := fun e => by rw [e] at hp1; omega
          have hMB := (mem_filter.1 (mem_inter.1 (mem_filter.1 hM).1).1).1
          have hNB := (mem_filter.1 (mem_inter.1 (mem_filter.1 hN).1).1).1
          exact g.eq (mem_ph1_base hMB).1 (mem_ph1_base hNB).1 hne hp1M hp2M hp1N hp2N
      rw [card_product] at hHcr_le
      omega
    -- Voor elk punt y ∈ S5 geldt: 5 ≤ 1 + S6.card + (thru B2_out y).card.
    have hS5_out_ge : ∀ y ∈ S5, 5 ≤ 1 + S6.card + (thru B2_out y).card := by
      intro y hy
      have hyL : y ∉ L := (mem_sdiff.1 (mem_filter.1 hy).1).2
      have hdeg5 : (thru B y).card = 5 := (mem_filter.1 hy).2
      have hy_not_S6 : y ∉ S6 := fun h => by have := (mem_filter.1 h).2; omega
      have hcov : thru B y ⊆ thru B3 y ∪ thru B2_hit y ∪ thru B2_out y := by
        intro N hN
        obtain ⟨hNB, hyN⟩ := mem_thru.1 hN
        rcases mem_union.1 (hBpart hNB) with hB2 | hB3
        · by_cases hd : Disjoint (N \ L) S6
          · exact mem_union_right _ (mem_thru.2 ⟨mem_filter.2 ⟨hB2, hd⟩, hyN⟩)
          · exact mem_union_left _ (mem_union_right _ (mem_thru.2 ⟨mem_filter.2 ⟨hB2, hd⟩, hyN⟩))
        · exact mem_union_left _ (mem_union_left _ (mem_thru.2 ⟨hB3, hyN⟩))
      have hB3_1 : (thru B3 y).card ≤ 1 := thru_B3_le_one_of_deg5 g h6 hyL hdeg5
      have hhit_le : (thru B2_hit y).card ≤ S6.card := by
        apply countVia (thru B2_hit y) S6 (fun M x => x ∈ M \ L)
        · intro M hM
          obtain ⟨x, hxM, hxS6⟩ := not_disjoint_iff.1 (mem_filter.1 (mem_thru.1 hM).1).2
          exact ⟨x, hxS6, hxM⟩
        · intro M hM N hN x hxS6 hxM hxN
          have hyx : y ≠ x := fun e => hy_not_S6 (e ▸ hxS6)
          have hMB := (mem_filter.1 (mem_filter.1 (mem_thru.1 hM).1).1).1
          have hNB := (mem_filter.1 (mem_filter.1 (mem_thru.1 hN).1).1).1
          exact g.eq (mem_ph1_base hMB).1 (mem_ph1_base hNB).1 hyx
            (mem_thru.1 hM).2 (mem_sdiff.1 hxM).1 (mem_thru.1 hN).2 (mem_sdiff.1 hxN).1
      have htot := (card_le_card hcov).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      omega
    -- Dekking H1 ⊆ (H1 ∩ B2) ∪ B3:
    have hH1_cov : H1.card ≤ (H1 ∩ B2).card + B3.card := by
      have hsub : H1 ⊆ (H1 ∩ B2) ∪ B3 := by
        intro M hM
        have hMB := (mem_filter.1 hM).1
        rcases mem_union.1 (hBpart hMB) with hB2 | hB3
        · exact mem_union_left _ (mem_inter.2 ⟨hM, hB2⟩)
        · exact mem_union_right _ hB3
      exact (card_le_card hsub).trans (card_union_le _ _)
    -- Gevalsplitsing op S6.card ∈ {0, 1, 2, 3, 4}:
    have hS6_cases : S6.card = 0 ∨ S6.card = 1 ∨ S6.card = 2 ∨ S6.card = 3 ∨ S6.card = 4 := by
      omega
    rcases hS6_cases with h0 | h1 | h2 | h3 | h4
    · have hch0 : S6.card.choose 2 = 0 := by rw [h0]; decide
      rw [hch0, h0] at hH1_B2_le
      omega
    · obtain ⟨s, hsEq⟩ := card_eq_one.1 h1
      have hsub_s : H1 ∩ B2 ⊆ thru B s := by
        intro M hM
        obtain ⟨hMH1, hMB2⟩ := mem_inter.1 hM
        obtain ⟨hMB, h11⟩ := mem_filter.1 hMH1
        have hhit := (heavy1_B2_endpoints g hL h6 hMB (mem_filter.1 hMB2).2 h11).1
        obtain ⟨x, hxML, hxS6⟩ := not_disjoint_iff.1 hhit
        have hxs : x = s := mem_singleton.1 (hsEq ▸ hxS6)
        exact mem_thru.2 ⟨hMB, hxs ▸ (mem_sdiff.1 hxML).1⟩
      have hsS6 : s ∈ S6 := hsEq ▸ mem_singleton_self s
      have h6s : (thru B s).card = 6 := (mem_filter.1 hsS6).2
      have hle6 : (H1 ∩ B2).card ≤ 6 := (card_le_card hsub_s).trans (by omega)
      omega
    · have hch2 : S6.card.choose 2 = 1 := by rw [h2]; decide
      rw [hch2, h2] at hB2hit_ge hH1_B2_le
      have hB3_le3 : B3.card ≤ 3 := by omega
      by_cases hB3_3 : B3.card = 3
      · have hBout1 : B2_out.card ≤ 1 := by omega
        have hS5_0 : S5.card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro y hy
          have hge := hS5_out_ge y hy
          have hle : (thru B2_out y).card ≤ B2_out.card := card_le_card (filter_subset _ _)
          omega
        omega
      · have hBout4 : B2_out.card ≤ 4 := by omega
        -- Dubbele telling: 2 * S5.card ≤ ∑ y ∈ S5, (thru B2_out y).card ≤ 2 * B2_out.card.
        have hdc_out : ∑ y ∈ S5, (thru B2_out y).card ≤ 2 * B2_out.card := by
          have h1 : ∀ y ∈ S5, (thru B2_out y).card =
              ∑ M ∈ B2_out, if y ∈ M \ L then 1 else 0 := by
            intro y hy
            have hyL : y ∉ L := (mem_sdiff.1 (mem_filter.1 hy).1).2
            rw [thru, card_filter]
            refine sum_congr rfl (fun M _ => ?_)
            simp [mem_sdiff, hyL]
          rw [sum_congr rfl h1, sum_comm]
          have hle := sum_le_card_nsmul B2_out
            (fun M => ∑ y ∈ S5, if y ∈ M \ L then 1 else 0) 2 (fun M hM => by
              rw [← card_filter]
              have hsub : S5.filter (fun y => y ∈ M \ L) ⊆ M \ L := fun y hy => (mem_filter.1 hy).2
              have h2M := (mem_filter.1 (mem_filter.1 hM).1).2
              exact (card_le_card hsub).trans (by omega))
          simpa [mul_comm] using hle
        have hlow : S5.card * 2 ≤ ∑ y ∈ S5, (thru B2_out y).card :=
          card_nsmul_le_sum S5 (fun y => (thru B2_out y).card) 2 (fun y hy => by
            have := hS5_out_ge y hy; omega)
        have hS5_le4 : S5.card ≤ 4 := by omega
        omega
    · have hch3 : S6.card.choose 2 = 3 := by rw [h3]; decide
      rw [hch3, h3] at hB2hit_ge hH1_B2_le
      have hBout0 : B2_out.card = 0 := by omega
      have hB3_le2 : B3.card ≤ 2 := by omega
      have hS5_0 : S5.card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro y hy
        have hge := hS5_out_ge y hy
        have hle : (thru B2_out y).card ≤ B2_out.card := card_le_card (filter_subset _ _)
        omega
      omega
    · have hch4 : S6.card.choose 2 = 6 := by rw [h4]; decide
      rw [hch4, h4] at hB2hit_ge
      omega

/-- Bij budget ≤ 1 (`∀ M ∈ fixed, f M = 0 ∨ f M = γ`) geldt `wt6 M ≤ 1` voor elke lijn `M`. -/
theorem wt6_le_one_of_budget_one {fixed : Finset Line} {f : Line → Fin 13} {γ : Fin 13}
    (hf : ∀ M ∈ fixed, f M = 0 ∨ f M = γ) (pm : P → P) (M : Line) :
    wt6 F L fixed f pm γ M ≤ 1 := by
  classical
  have hsub : univ.erase (0 : Fin 13) ∩
      (((Hp F L).filter (fun N => N ∈ fixed ∧ Conf M N)).image f ∪ forb6 F L pm γ M) ⊆ {γ} := by
    intro c hc
    obtain ⟨hc0, hor⟩ := mem_inter.1 hc
    have hne0 : c ≠ 0 := (mem_erase.1 hc0).1
    rcases mem_union.1 hor with him | hfb
    · obtain ⟨N, hN, rfl⟩ := mem_image.1 him
      rcases hf N (mem_filter.1 hN).2.1 with h0 | hγ
      · exact absurd h0 hne0
      · exact mem_singleton.2 hγ
    · unfold forb6 at hfb
      split_ifs at hfb with hex
      · exact hfb
      · exact (notMem_empty _ hfb).elim
  exact (card_le_card hsub).trans (by simp)

/-- Ontlaadt de zware-lijnvoorwaarde van `LL.rule6h` voor elke budget-1-keuze bij `0 < u F L`. -/
theorem heavy_of_budget_one (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hu : 0 < u F L) {fixed : Finset Line} (Lfix : L ∈ fixed)
    {f : Line → Fin 13} {γ : Fin 13} (hf : ∀ M ∈ fixed, f M = 0 ∨ f M = γ) (pm : P → P) :
    ∀ M ∈ heavyOf (ph1 F L fixed) (wt6 F L fixed f pm γ),
      wt6 F L fixed f pm γ M +
        ((heavyOf (ph1 F L fixed) (wt6 F L fixed f pm γ)).filter (Conf M)).card < 12 := by
  classical
  intro M hM
  set B := ph1 F L {L}
  set H1 := B.filter (fun N => 11 ≤ (B.filter (Conf N)).card)
  have hph_sub : ph1 F L fixed ⊆ B := by
    intro N hN
    obtain ⟨hNs, hno2⟩ := mem_filter.1 hN
    obtain ⟨hNHp, hNnf⟩ := mem_sdiff.1 hNs
    exact mem_filter.2 ⟨mem_sdiff.2 ⟨hNHp, fun h => hNnf (mem_singleton.1 h ▸ Lfix)⟩, hno2⟩
  have hw : ∀ N, wt6 F L fixed f pm γ N ≤ 1 := fun N => wt6_le_one_of_budget_one hf pm N
  have hH_sub : heavyOf (ph1 F L fixed) (wt6 F L fixed f pm γ) ⊆ H1 := by
    intro N hN
    obtain ⟨hNp, h12⟩ := mem_filter.1 hN
    have h1 := hw N
    have hle := card_le_card (filter_subset_filter (Conf N) hph_sub)
    exact mem_filter.2 ⟨hph_sub hNp, by omega⟩
  have hMH1 : M ∈ H1 := hH_sub hM
  have hconf_sub : (heavyOf (ph1 F L fixed) (wt6 F L fixed f pm γ)).filter (Conf M) ⊆ H1.erase M := by
    intro N hN
    obtain ⟨hNH, hne, -⟩ := mem_filter.1 hN
    exact mem_erase.2 ⟨hne.symm, hH_sub hNH⟩
  have hle_er := card_le_card hconf_sub
  rw [card_erase_of_mem hMH1] at hle_er
  have h11 : H1.card ≤ 11 := heavy1_card_le_of_u_pos g hL h6 hu
  have h1M := hw M
  omega

end Heavy1


end EFL13C1Census
