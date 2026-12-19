module
public import EFL13.R6.C1Cases
@[expose] public section

/-!
# Sluiting van c1 voor de 3-lijnruimte (`(D6 F L).card = 4`, ruimte 22)

Antigravity — Gemini 4 Neon (Extra High), 7 december 2026. Privé.

Modulair meetkundig bewijs voor alle `1 ≤ u ≤ 6` (zonder enumeratie of `EnumHyp`):
* `d6_eq4_Tdeg5`: elk punt van `T = (univ \ L) \ D6` heeft totaal graad ≤ 5.
* `d6_eq4_pm_out_of_u_ge4`: bij `u ≥ 4` ligt minstens één perfecte matching van `D6` in `Out`.
* `d6_eq4_colorable_of_u_ge4`: sluit alle `u ∈ {4, 5, 6}` (inclusief `|Pi| = 5` bij `u = 4`).
* `d6_eq4_pi_le4_of_u_le3`: bij `u ≤ 3` en `K = 0` geldt `(Pi F L).card ≤ 4`.
* `d6_eq4_colorable_of_all_pm_shared`: als alle drie perfecte matchings van `D6` ankers delen,
  levert een expliciete 3-matching in `Out` tussen `T` en `D6` een kleuring.
* `c1_colorable_d6_eq4`: hoofdresultaat voor `(D6 F L).card = 4`.
-/

namespace EFL13C1Census
open Finset LL EFL13C9Census EFL13K0Census

section D6Four
variable {F : Finset Line} {L : Line}

private theorem d6_eq4_Tdeg5 (g : Space F) (h6 : L.card = 6) (hd4 : (D6 F L).card = 4)
    {NT : Line} (hNTH : NT ∈ Hp F L) (hNTL : NT ≠ L) (hNTeq : NT \ L = (univ \ L) \ D6 F L)
    {t : P} (htT : t ∈ (univ \ L) \ D6 F L) :
    (thru (Anc F L) t).card + o F L t ≤ 5 := by
  classical
  have hD6sub : D6 F L ⊆ univ \ L := filter_subset _ _
  have hT3 : ((univ \ L) \ D6 F L).card = 3 := by
    rw [card_sdiff_of_subset hD6sub, card_outside_seven h6, hd4]
  have htL : t ∉ L := (mem_sdiff.1 (mem_sdiff.1 htT).1).2
  have htNT : t ∈ NT \ L := by rw [hNTeq]; exact htT
  set St := thru (Anc F L) t ∪ thru (Out F L) t
  have hNTT : NT ∈ St := by
    rcases hp_cases hNTH with rfl | hA | hO
    · exact (hNTL rfl).elim
    · exact mem_union_left _ (mem_thru.2 ⟨hA, (mem_sdiff.1 htNT).1⟩)
    · exact mem_union_right _ (mem_thru.2 ⟨hO, (mem_sdiff.1 htNT).1⟩)
  have hsum := thru_anc_out_sum_le g h6 htL
  rw [← add_sum_erase _ _ hNTT] at hsum
  have hNT2 : ((NT \ L).erase t).card = 2 := by
    rw [card_erase_of_mem htNT, hNTeq, hT3]
  have hrest : (St.erase NT).card * 1 ≤ ∑ M ∈ St.erase NT, ((M \ L).erase t).card := by
    refine card_nsmul_le_sum _ _ 1 (fun M hM => ?_)
    rcases mem_union.1 (mem_of_mem_erase hM) with hA | hO
    · have h2 := (mem_filter.1 (mem_thru.1 hA).1).2.2.2
      rw [card_erase_of_mem (mem_sdiff.2 ⟨(mem_thru.1 hA).2, htL⟩)]; omega
    · obtain ⟨hMF, hdisj⟩ := mem_filter.1 (mem_thru.1 hO).1
      rw [card_erase_of_mem (mem_sdiff.2 ⟨(mem_thru.1 hO).2, htL⟩),
        sdiff_eq_self_of_disjoint hdisj]
      have := g.size M hMF; omega
  have hSeq : St.card = (thru (Anc F L) t).card + o F L t :=
    card_union_of_disjoint thru_anc_out_disjoint
  rw [card_erase_of_mem hNTT] at hrest
  omega

private theorem anc_ne_of_meet_outside (g : Space F) {A B : Line} (hAA : A ∈ Anc F L)
    (hBA : B ∈ Anc F L) (hnd : ¬ Disjoint (A \ L) (B \ L)) (hne : A ≠ B)
    {a b : P} (ha : a ∈ A ∩ L) (hb : b ∈ B ∩ L) : a ≠ b := by
  intro e
  obtain ⟨w, hwA, hwB⟩ := not_disjoint_iff.1 hnd
  have haw : a ≠ w := fun h => (mem_sdiff.1 hwA).2 (h ▸ (mem_inter.1 ha).2)
  exact hne (g.eq (mem_filter.1 hAA).1 (mem_filter.1 hBA).1 haw
    (mem_inter.1 ha).1 (mem_sdiff.1 hwA).1 (e ▸ (mem_inter.1 hb).1) (mem_sdiff.1 hwB).1)

private theorem d6_eq4_pm_out_of_u_ge4 (g : Space F) (h6 : L.card = 6)
    (hu4 : 4 ≤ u F L) {v1 v2 v3 v4 : P}
    (hv12 : v1 ≠ v2) (hv13 : v1 ≠ v3) (hv14 : v1 ≠ v4)
    (hv23 : v2 ≠ v3) (hv24 : v2 ≠ v4) (hv34 : v3 ≠ v4)
    (hD6_eq : D6 F L = {v1, v2, v3, v4})
    {N12 N34 N13 N24 N14 N23 : Line}
    (hN12H : N12 ∈ Hp F L) (hN12L : N12 ≠ L) (hN12eq : N12 \ L = {v1, v2})
    (hN34H : N34 ∈ Hp F L) (hN34L : N34 ≠ L) (hN34eq : N34 \ L = {v3, v4})
    (hN13H : N13 ∈ Hp F L) (hN13L : N13 ≠ L) (hN13eq : N13 \ L = {v1, v3})
    (hN24H : N24 ∈ Hp F L) (hN24L : N24 ≠ L) (hN24eq : N24 \ L = {v2, v4})
    (hN14H : N14 ∈ Hp F L) (hN14L : N14 ≠ L) (hN14eq : N14 \ L = {v1, v4})
    (hN23H : N23 ∈ Hp F L) (hN23L : N23 ≠ L) (hN23eq : N23 \ L = {v2, v3}) :
    ∃ Ea Eb, Ea ∈ Out F L ∧ Eb ∈ Out F L ∧ Disjoint Ea Eb ∧ Ea ∪ Eb = D6 F L := by
  have _ := h6
  have hmk : ∀ (A B : Line) (x y z w : P),
      A ∈ Out F L → B ∈ Out F L → A \ L = {x, y} → B \ L = {z, w} →
      x ≠ z → x ≠ w → y ≠ z → y ≠ w → ({x, y, z, w} : Finset P) = D6 F L →
      ∃ Ea Eb, Ea ∈ Out F L ∧ Eb ∈ Out F L ∧ Disjoint Ea Eb ∧ Ea ∪ Eb = D6 F L := by
    intro A B x y z w hAO hBO hAe hBe h1 h2 h3 h4 hD
    refine ⟨A, B, hAO, hBO, ?_, ?_⟩
    · rw [← out_sdiff hAO, ← out_sdiff hBO, hAe, hBe]; exact disj_pair h1 h2 h3 h4
    · rw [← out_sdiff hAO, ← out_sdiff hBO, hAe, hBe, ← hD]
      ext q; simp only [mem_union, mem_insert, mem_singleton]; tauto
  by_cases h1 : N12 ∈ Out F L ∧ N34 ∈ Out F L
  · exact hmk N12 N34 v1 v2 v3 v4 h1.1 h1.2 hN12eq hN34eq hv13 hv14 hv23 hv24 hD6_eq.symm
  by_cases h2 : N13 ∈ Out F L ∧ N24 ∈ Out F L
  · exact hmk N13 N24 v1 v3 v2 v4 h2.1 h2.2 hN13eq hN24eq hv12 hv14 hv23.symm hv34
      (by rw [hD6_eq]; ext q; simp only [mem_insert, mem_singleton, or_left_comm])
  by_cases h3 : N14 ∈ Out F L ∧ N23 ∈ Out F L
  · exact hmk N14 N23 v1 v4 v2 v3 h3.1 h3.2 hN14eq hN23eq hv12 hv13 hv24.symm hv34.symm
      (by rw [hD6_eq]; ext q; simp only [mem_insert, mem_singleton, or_left_comm, or_comm])
  exfalso
  have pickAnc : ∀ (A B : Line), A ∈ Hp F L → A ≠ L → B ∈ Hp F L → B ≠ L →
      ¬ (A ∈ Out F L ∧ B ∈ Out F L) → (A ∈ Anc F L) ∨ (B ∈ Anc F L) := by
    intro A B hAH hAL hBH hBL hno
    rcases hp_cases hAH with rfl | hA | hAO
    · exact (hAL rfl).elim
    · exact Or.inl hA
    · rcases hp_cases hBH with rfl | hB | hBO
      · exact (hBL rfl).elim
      · exact Or.inr hB
      · exact (hno ⟨hAO, hBO⟩).elim
  have hE1 : ∃ E1 ∈ Anc F L, E1 \ L = {v1, v2} ∨ E1 \ L = {v3, v4} := by
    rcases pickAnc N12 N34 hN12H hN12L hN34H hN34L h1 with h | h
    · exact ⟨N12, h, Or.inl hN12eq⟩
    · exact ⟨N34, h, Or.inr hN34eq⟩
  have hE2 : ∃ E2 ∈ Anc F L, E2 \ L = {v1, v3} ∨ E2 \ L = {v2, v4} := by
    rcases pickAnc N13 N24 hN13H hN13L hN24H hN24L h2 with h | h
    · exact ⟨N13, h, Or.inl hN13eq⟩
    · exact ⟨N24, h, Or.inr hN24eq⟩
  have hE3 : ∃ E3 ∈ Anc F L, E3 \ L = {v1, v4} ∨ E3 \ L = {v2, v3} := by
    rcases pickAnc N14 N23 hN14H hN14L hN23H hN23L h3 with h | h
    · exact ⟨N14, h, Or.inl hN14eq⟩
    · exact ⟨N23, h, Or.inr hN23eq⟩
  obtain ⟨E1, hE1A, hE1e⟩ := hE1
  obtain ⟨E2, hE2A, hE2e⟩ := hE2
  obtain ⟨E3, hE3A, hE3e⟩ := hE3
  obtain ⟨a1, ha1E, ha1L⟩ := not_disjoint_iff.1 (mem_filter.1 hE1A).2.2.1
  obtain ⟨a2, ha2E, ha2L⟩ := not_disjoint_iff.1 (mem_filter.1 hE2A).2.2.1
  obtain ⟨a3, ha3E, ha3L⟩ := not_disjoint_iff.1 (mem_filter.1 hE3A).2.2.1
  have hpair_hit : ∀ {x y z w : P}, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      ∀ {S1 S2 : Finset P}, (S1 = {x, y} ∨ S1 = {z, w}) → (S2 = {x, z} ∨ S2 = {y, w}) →
      ¬ Disjoint S1 S2 ∧ S1 ≠ S2 := by
    intro x y z w hxy hxz hxw hyz hyw hzw S1 S2 hS1 hS2
    rcases hS1 with rfl | rfl <;> rcases hS2 with rfl | rfl
    · refine ⟨not_disjoint_iff.2 ⟨x, mem_insert_self _ _, mem_insert_self _ _⟩, fun e => ?_⟩
      have hy : y ∈ ({x, z} : Finset P) := e ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.1 hy with h | h
      · exact hxy h.symm
      · exact hyz (mem_singleton.1 h)
    · refine ⟨not_disjoint_iff.2 ⟨y, mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _⟩, fun e => ?_⟩
      have hx : x ∈ ({y, w} : Finset P) := e ▸ mem_insert_self _ _
      rcases mem_insert.1 hx with h | h
      · exact hxy h
      · exact hxw (mem_singleton.1 h)
    · refine ⟨not_disjoint_iff.2 ⟨z, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩, fun e => ?_⟩
      have hw : w ∈ ({x, z} : Finset P) := e ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.1 hw with h | h
      · exact hxw h.symm
      · exact hzw (mem_singleton.1 h).symm
    · refine ⟨not_disjoint_iff.2 ⟨w, mem_insert_of_mem (mem_singleton_self _),
        mem_insert_of_mem (mem_singleton_self _)⟩, fun e => ?_⟩
      have hz : z ∈ ({y, w} : Finset P) := e ▸ mem_insert_self _ _
      rcases mem_insert.1 hz with h | h
      · exact hyz h.symm
      · exact hzw (mem_singleton.1 h)
  have h12 := hpair_hit hv12 hv13 hv14 hv23 hv24 hv34 hE1e hE2e
  have hE1e' : E1 \ L = {v1, v2} ∨ E1 \ L = {v4, v3} :=
    hE1e.imp id (fun h => h.trans (pair_comm v3 v4))
  have hE3e' : E3 \ L = {v1, v4} ∨ E3 \ L = {v3, v2} :=
    hE3e.imp id (fun h => h.trans (pair_comm v2 v3))
  have hE2e' : E2 \ L = {v1, v3} ∨ E2 \ L = {v4, v2} :=
    hE2e.imp id (fun h => h.trans (pair_comm v2 v4))
  have h13 := hpair_hit hv12 hv14 hv13 hv24 hv23 hv34.symm hE1e' hE3e
  have h23 := hpair_hit hv13 hv14 hv12 hv34 hv23.symm hv24.symm hE2e' hE3e'
  have ha12 : a1 ≠ a2 := anc_ne_of_meet_outside g hE1A hE2A h12.1
    (fun e => h12.2 (congrArg (· \ L) e)) (mem_inter.2 ⟨ha1E, ha1L⟩) (mem_inter.2 ⟨ha2E, ha2L⟩)
  have ha13 : a1 ≠ a3 := anc_ne_of_meet_outside g hE1A hE3A h13.1
    (fun e => h13.2 (congrArg (· \ L) e)) (mem_inter.2 ⟨ha1E, ha1L⟩) (mem_inter.2 ⟨ha3E, ha3L⟩)
  have ha23 : a2 ≠ a3 := anc_ne_of_meet_outside g hE2A hE3A h23.1
    (fun e => h23.2 (congrArg (· \ L) e)) (mem_inter.2 ⟨ha2E, ha2L⟩) (mem_inter.2 ⟨ha3E, ha3L⟩)
  have hsub : ({a1, a2, a3} : Finset P) ⊆ L.filter (fun a => 0 < r F L a) := by
    intro a ha; simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact mem_filter.2 ⟨ha1L, card_pos.2 ⟨E1, mem_thru.2 ⟨hE1A, ha1E⟩⟩⟩
    · exact mem_filter.2 ⟨ha2L, card_pos.2 ⟨E2, mem_thru.2 ⟨hE2A, ha2E⟩⟩⟩
    · exact mem_filter.2 ⟨ha3L, card_pos.2 ⟨E3, mem_thru.2 ⟨hE3A, ha3E⟩⟩⟩
  have hc := card_le_card hsub
  rw [card_insert_of_notMem (by simp [ha12, ha13]), card_pair ha23] at hc
  unfold u at hu4
  omega

private theorem d6_eq4_colorable_of_u_ge4 (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hK : K F L = 0) (hu : 0 < u F L) (hd4 : (D6 F L).card = 4) (hu4 : 4 ≤ u F L)
    {NT : Line} (hNTH : NT ∈ Hp F L) (hNTL : NT ≠ L) (hNTeq : NT \ L = (univ \ L) \ D6 F L)
    {Ea Eb : Line} (hEaO : Ea ∈ Out F L) (hEbO : Eb ∈ Out F L)
    (hdisj_ab : Disjoint Ea Eb) (hab_eq : Ea ∪ Eb = D6 F L) :
    EFL13Completion.Colorable F := by
  classical
  have hseven := card_outside_seven h6
  have hD6sub : D6 F L ⊆ univ \ L := filter_subset _ _
  set T := (univ \ L) \ D6 F L
  by_cases hNTO : NT ∈ Out F L
  · have hNT_eq : NT = T := by rw [← out_sdiff hNTO, hNTeq]
    have hda : Disjoint Ea NT := by
      rw [hNT_eq, disjoint_left]; intro z hzE hzT
      exact (mem_sdiff.1 hzT).2 (hab_eq ▸ mem_union_left _ hzE)
    have hdb : Disjoint Eb NT := by
      rw [hNT_eq, disjoint_left]; intro z hzE hzT
      exact (mem_sdiff.1 hzT).2 (hab_eq ▸ mem_union_right _ hzE)
    have hcov7 : ∀ x ∈ univ \ L, ∃ M ∈ ({Ea, Eb, NT} : Finset Line), x ∈ M := by
      intro x hxX
      by_cases hxD : x ∈ D6 F L
      · rcases mem_union.1 (hab_eq ▸ hxD) with h | h
        · exact ⟨Ea, mem_insert_self _ _, h⟩
        · exact ⟨Eb, mem_insert_of_mem (mem_insert_self _ _), h⟩
      · exact ⟨NT, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
          hNT_eq.symm ▸ mem_sdiff.2 ⟨hxX, hxD⟩⟩
    refine colorable_of_c1_cover g hL h6 hK hu {Ea, Eb, NT} ?_
      (match_three hdisj_ab hda hdb) (fun x hx => hcov7 x (mem_filter.1 hx).1)
      ∅ (empty_subset _) (by simp [IsMatch])
      (fun x hx => Or.inl (hcov7 x (hD6sub hx))) ?_
    · intro M hM; simp only [mem_insert, mem_singleton] at hM
      rcases hM with rfl | rfl | rfl <;> assumption
    · have : (univ \ L).filter (fun x => ∀ N ∈ (∅ : Finset Line), x ∉ N) = univ \ L := by ext x; simp
      rw [this, hseven]; unfold u; omega
  · have hNTA : NT ∈ Anc F L := by
      rcases hp_cases hNTH with h | h | h
      · exact (hNTL h).elim
      · exact h
      · exact (hNTO h).elim
    obtain ⟨a0, ha0NT, ha0L⟩ := not_disjoint_iff.1 (mem_filter.1 hNTA).2.2.1
    have hu5 : u F L ≤ 5 := by
      have h1 : 1 ≤ (L.filter (fun a => 0 < r F L a)).card :=
        card_pos.2 ⟨a0, mem_filter.2 ⟨ha0L, card_pos.2 ⟨NT, mem_thru.2 ⟨hNTA, ha0NT⟩⟩⟩⟩
      unfold u; omega
    by_cases hPiT : Disjoint (Pi F L) T
    · have hcovD6 : ∀ x ∈ D6 F L, ∃ M ∈ ({Ea, Eb} : Finset Line), x ∈ M := fun x hx => by
        rcases mem_union.1 (hab_eq ▸ hx) with h | h
        · exact ⟨Ea, mem_insert_self _ _, h⟩
        · exact ⟨Eb, mem_insert_of_mem (mem_singleton_self _), h⟩
      refine colorable_of_c1_cover g hL h6 hK hu {Ea, Eb} ?_ (match_two hdisj_ab) ?_
        ∅ (empty_subset _) (by simp [IsMatch]) (fun x hx => Or.inl (hcovD6 x hx)) ?_
      · intro M hM; rcases mem_insert.1 hM with rfl | hM
        · exact hEaO
        · rw [mem_singleton.1 hM]; exact hEbO
      · intro x hxPi
        have hxD : x ∈ D6 F L := by
          by_contra hxD
          exact disjoint_left.1 hPiT hxPi (mem_sdiff.2 ⟨(mem_filter.1 hxPi).1, hxD⟩)
        exact hcovD6 x hxD
      · have : (univ \ L).filter (fun x => ∀ N ∈ (∅ : Finset Line), x ∉ N) = univ \ L := by ext x; simp
        rw [this, hseven]; omega
    · obtain ⟨t, htPi, htT⟩ := not_disjoint_iff.1 hPiT
      have htL : t ∉ L := (mem_sdiff.1 (mem_sdiff.1 htT).1).2
      have hcov_a0_T : ∀ s ∈ T, covered F L a0 s := fun s hs =>
        ⟨NT, hNTA, ha0NT, (mem_sdiff.1 (hNTeq.symm ▸ hs)).1⟩
      have hto4 : o F L t ≤ 4 := by
        have h5 := d6_eq4_Tdeg5 g h6 hd4 hNTH hNTL hNTeq htT
        have h1 : 1 ≤ (thru (Anc F L) t).card :=
          card_pos.2 ⟨NT, mem_thru.2 ⟨hNTA, (mem_sdiff.1 (hNTeq.symm ▸ htT)).1⟩⟩
        omega
      obtain ⟨-, a1, ha1L, hdem1, hneed1⟩ := mem_filter.1 htPi
      have hnc1 : ¬ covered F L a1 t := (mem_filter.1 hdem1).2.2
      have ha10 : a1 ≠ a0 := fun e => hnc1 (e ▸ hcov_a0_T t htT)
      have hr1 : r F L a1 = 3 := by
        have := r_le_three g h6 ha1L; unfold need at hneed1; omega
      have hcov1 : ∀ y ∈ univ \ L, y ≠ t → covered F L a1 y :=
        r3_covers_erase g h6 ha1L hr1 htL hnc1
      have honly2 : ∀ a ∈ L, 0 < r F L a → a = a0 ∨ a = a1 := by
        have hsub : ({a0, a1} : Finset P) ⊆ L.filter (fun a => 0 < r F L a) := by
          intro a ha; rcases mem_insert.1 ha with rfl | ha
          · exact mem_filter.2 ⟨ha0L, card_pos.2 ⟨NT, mem_thru.2 ⟨hNTA, ha0NT⟩⟩⟩
          · rw [mem_singleton.1 ha]; exact mem_filter.2 ⟨ha1L, by omega⟩
        have hle2 : (L.filter (fun a => 0 < r F L a)).card ≤ 2 := by unfold u at hu4; omega
        have heq : L.filter (fun a => 0 < r F L a) = {a0, a1} :=
          (eq_of_subset_of_card_le hsub (by rw [card_pair ha10.symm]; exact hle2)).symm
        intro a haL hrpos
        have : a ∈ ({a0, a1} : Finset P) := heq ▸ mem_filter.2 ⟨haL, hrpos⟩
        rcases mem_insert.1 this with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (mem_singleton.1 h)
      have hPi_sub : Pi F L ⊆ insert t (D6 F L) := by
        intro s hsPi
        by_cases hsD : s ∈ D6 F L
        · exact mem_insert_of_mem hsD
        · by_cases est : s = t
          · rw [est]; exact mem_insert_self _ _
          · exfalso
            have hsX : s ∈ univ \ L := (mem_filter.1 hsPi).1
            have hsT : s ∈ T := mem_sdiff.2 ⟨hsX, hsD⟩
            obtain ⟨-, a, haL, hdem, -⟩ := mem_filter.1 hsPi
            rcases honly2 a haL (mem_filter.1 hdem).2.1 with rfl | rfl
            · exact (mem_filter.1 hdem).2.2 (hcov_a0_T s hsT)
            · exact (mem_filter.1 hdem).2.2 (hcov1 s hsX est)
      have hex_skip : ∃ u_skip ∈ D6 F L, u_skip ∉ Pi F L := by
        by_cases hr0_1 : r F L a0 = 1
        · obtain ⟨v1, hv1D⟩ := card_pos.1 (by omega : 0 < (D6 F L).card)
          have hv1L : v1 ∉ L := (mem_sdiff.1 (hD6sub hv1D)).2
          refine ⟨v1, hv1D, fun hv1Pi => ?_⟩
          obtain ⟨-, a, haL, hdem, hneed⟩ := mem_filter.1 hv1Pi
          have hv1_ne_t : v1 ≠ t := fun e => (mem_sdiff.1 htT).2 (e ▸ hv1D)
          rcases honly2 a haL (mem_filter.1 hdem).2.1 with rfl | rfl
          · obtain ⟨N1, hN1A, -, hv1N1⟩ := hcov1 v1 (hD6sub hv1D) hv1_ne_t
            have ho5 : o F L v1 ≤ 5 := by
              have hpos : 1 ≤ (thru (Anc F L) v1).card := card_pos.2 ⟨N1, mem_thru.2 ⟨hN1A, hv1N1⟩⟩
              have hb := outside_budget g hv1L; rw [hseven] at hb; omega
            unfold need at hneed; omega
          · exact (mem_filter.1 hdem).2.2 (hcov1 v1 (hD6sub hv1D) hv1_ne_t)
        · have hr0_2 : 2 ≤ r F L a0 := by
            have h1 : 1 ≤ r F L a0 := card_pos.2 ⟨NT, mem_thru.2 ⟨hNTA, ha0NT⟩⟩
            omega
          have her_pos : 0 < ((thru (Anc F L) a0).erase NT).card := by
            rw [card_erase_of_mem (mem_thru.2 ⟨hNTA, ha0NT⟩)]; unfold r at hr0_2; omega
          obtain ⟨N0, hN0e⟩ := card_pos.1 her_pos
          have hN0_ne : N0 ≠ NT := ne_of_mem_erase hN0e
          have hN0A : N0 ∈ Anc F L := (mem_thru.1 (mem_of_mem_erase hN0e)).1
          have ha0N0 : a0 ∈ N0 := (mem_thru.1 (mem_of_mem_erase hN0e)).2
          obtain ⟨u_skip, huN0⟩ := card_pos.1
            (by have := (mem_filter.1 hN0A).2.2.2; omega : 0 < (N0 \ L).card)
          have huL : u_skip ∉ L := (mem_sdiff.1 huN0).2
          have huD6 : u_skip ∈ D6 F L := by
            by_contra huD
            have huT : u_skip ∈ T := mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, huL⟩, huD⟩
            have huNT : u_skip ∈ NT := (mem_sdiff.1 (hNTeq.symm ▸ huT)).1
            exact hN0_ne (g.eq (mem_filter.1 hN0A).1 (mem_filter.1 hNTA).1
              (fun e : a0 = u_skip => huL (e ▸ ha0L)) ha0N0 (mem_sdiff.1 huN0).1 ha0NT huNT)
          have hut : u_skip ≠ t := fun e => (mem_sdiff.1 htT).2 (e ▸ huD6)
          refine ⟨u_skip, huD6, fun huPi => ?_⟩
          obtain ⟨-, a, haL, hdem, -⟩ := mem_filter.1 huPi
          rcases honly2 a haL (mem_filter.1 hdem).2.1 with rfl | rfl
          · exact (mem_filter.1 hdem).2.2 ⟨N0, hN0A, ha0N0, (mem_sdiff.1 huN0).1⟩
          · exact (mem_filter.1 hdem).2.2 (hcov1 u_skip (hD6sub huD6) hut)
      obtain ⟨u_skip, huD6, hu_notPi⟩ := hex_skip
      have ht_out : ∀ w ∈ D6 F L, ∃ Nw ∈ Out F L, Nw = {t, w} := by
        intro w hwD
        have hwt : w ≠ t := fun e => (mem_sdiff.1 htT).2 (e ▸ hwD)
        obtain ⟨Nw, hNwH, hNwL, hNweq⟩ := d6_pair_line g h6 hwD htL hwt
        have hNwO : Nw ∈ Out F L := by
          rcases hp_cases hNwH with rfl | hNwA | hNwO
          · exact (hNwL rfl).elim
          · exfalso
            obtain ⟨a, haNw, haL⟩ := not_disjoint_iff.1 (mem_filter.1 hNwA).2.2.1
            have htNw : t ∈ Nw := (mem_sdiff.1 (hNweq ▸ mem_insert_of_mem (mem_singleton_self _))).1
            have hrpos : 0 < r F L a := card_pos.2 ⟨Nw, mem_thru.2 ⟨hNwA, haNw⟩⟩
            rcases honly2 a haL hrpos with ha0 | ha1
            · rw [ha0] at haNw
              have hEq := g.eq (mem_filter.1 hNwA).1 (mem_filter.1 hNTA).1
                (fun e : a0 = t => htL (e ▸ ha0L)) haNw htNw ha0NT (mem_sdiff.1 (hNTeq.symm ▸ htT)).1
              have hwNT : w ∈ NT \ L := mem_sdiff.2 ⟨hEq ▸ (mem_sdiff.1 (hNweq ▸ mem_insert_self _ _)).1,
                (mem_sdiff.1 (hD6sub hwD)).2⟩
              rw [hNTeq] at hwNT; exact (mem_sdiff.1 hwNT).2 hwD
            · rw [ha1] at haNw
              exact hnc1 ⟨Nw, hNwA, haNw, htNw⟩
          · exact hNwO
        exact ⟨Nw, hNwO, by rw [← out_sdiff hNwO, hNweq]; ext z; simp only [mem_insert, mem_singleton]; tauto⟩
      have hswap : ∀ (E1 E2 : Line), E1 ∈ Out F L → E2 ∈ Out F L → Disjoint E1 E2 →
          E1 ∪ E2 = D6 F L → u_skip ∈ E1 → EFL13Completion.Colorable F := by
        intro E1 E2 hE1O hE2O hdisj hU huE1
        have hE1_2 : E1.card = 2 := by
          have hE1H : E1 ∈ Hp F L := mem_filter.2 ⟨(mem_filter.1 hE1O).1,
            Or.inr (by rw [out_sdiff hE1O]; exact g.size E1 (mem_filter.1 hE1O).1)⟩
          have hE1L : E1 ≠ L := fun e => (mem_sdiff.1 (hD6sub huD6)).2 (e ▸ huE1)
          have := d6_all_pairs g h6 huD6 hE1H hE1L huE1
          rwa [out_sdiff hE1O] at this
        obtain ⟨w, hwE1⟩ := card_pos.1
          (by rw [card_erase_of_mem huE1, hE1_2]; omega : 0 < (E1.erase u_skip).card)
        have hwu : w ≠ u_skip := ne_of_mem_erase hwE1
        have hwD6 : w ∈ D6 F L := hU ▸ mem_union_left _ (mem_of_mem_erase hwE1)
        have hE1eq : E1 = {u_skip, w} := (eq_of_subset_of_card_le (by
          intro z hz; rcases mem_insert.1 hz with rfl | hz
          · exact huE1
          · rw [mem_singleton.1 hz]; exact mem_of_mem_erase hwE1) (by rw [hE1_2, card_pair hwu.symm])).symm
        obtain ⟨Nw, hNwO, hNweq⟩ := ht_out w hwD6
        have hdisj2 : Disjoint Nw E2 := by
          rw [hNweq, disjoint_left]; intro z hz hz2
          rcases mem_insert.1 hz with rfl | hz
          · exact (mem_sdiff.1 htT).2 (hU ▸ mem_union_right _ hz2)
          · rw [mem_singleton.1 hz] at hz2
            exact disjoint_left.1 hdisj (mem_of_mem_erase hwE1) hz2
        refine colorable_of_d0_le2 g hL h6 hK hu hu5 {Nw, E2} ?_ (match_two hdisj2) ?_ ?_
        · intro M hM; rcases mem_insert.1 hM with rfl | hM
          · exact hNwO
          · rw [mem_singleton.1 hM]; exact hE2O
        · intro x hxPi
          rcases mem_insert.1 (hPi_sub hxPi) with hxt | hxD
          · rw [hxt]; exact ⟨Nw, mem_insert_self _ _, hNweq ▸ mem_insert_self _ _⟩
          · rcases mem_union.1 (hU ▸ hxD) with hx1 | hx2
            · rw [hE1eq] at hx1
              rcases mem_insert.1 hx1 with hxu | hx1
              · exact (hu_notPi (hxu ▸ hxPi)).elim
              · rw [mem_singleton.1 hx1]
                exact ⟨Nw, mem_insert_self _ _, hNweq ▸ mem_insert_of_mem (mem_singleton_self _)⟩
            · exact ⟨E2, mem_insert_of_mem (mem_singleton_self _), hx2⟩
        · have hsub1 : (D6 F L).filter (fun x => ∀ M ∈ ({Nw, E2} : Finset Line), x ∉ M) ⊆ {u_skip} := by
            intro x hx
            obtain ⟨hxD, hno⟩ := mem_filter.1 hx
            rcases mem_union.1 (hU ▸ hxD) with hx1 | hx2
            · rw [hE1eq] at hx1
              rcases mem_insert.1 hx1 with rfl | hx1
              · exact mem_singleton_self _
              · exfalso; rw [mem_singleton.1 hx1] at hno
                exact hno Nw (mem_insert_self _ _) (hNweq ▸ mem_insert_of_mem (mem_singleton_self _))
            · exact (hno E2 (mem_insert_of_mem (mem_singleton_self _)) hx2).elim
          exact (card_le_card hsub1).trans (by simp)
      rcases mem_union.1 (hab_eq ▸ huD6) with hu1 | hu2
      · exact hswap Ea Eb hEaO hEbO hdisj_ab hab_eq hu1
      · exact hswap Eb Ea hEbO hEaO hdisj_ab.symm (by rw [union_comm]; exact hab_eq) hu2

private theorem d6_eq4_pi_le4_of_u_le3 (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hK : K F L = 0) (hd4 : (D6 F L).card = 4) (hu3 : u F L ≤ 3)
    {NT : Line} (hNTH : NT ∈ Hp F L) (hNTL : NT ≠ L) (hNTeq : NT \ L = (univ \ L) \ D6 F L) :
    (Pi F L).card ≤ 4 := by
  classical
  have hseven := card_outside_seven h6
  have hD6sub : D6 F L ⊆ univ \ L := filter_subset _ _
  set T := (univ \ L) \ D6 F L
  have hT3 : T.card = 3 := by rw [card_sdiff_of_subset hD6sub, hseven, hd4]
  by_contra h5'
  have h5 : 5 ≤ (Pi F L).card := by omega
  have ho5 : ∀ x ∈ Pi F L, 5 ≤ o F L x := pi_o_ge_five_of_ge_five g hL h6 h5
  set S0 := Pi F L ∩ T
  have hS0_ge1 : 1 ≤ S0.card := by
    have hcov : Pi F L ⊆ S0 ∪ D6 F L := fun x hx =>
      if h : x ∈ D6 F L then mem_union_right _ h
      else mem_union_left _ (mem_inter.2 ⟨hx, mem_sdiff.2 ⟨(mem_filter.1 hx).1, h⟩⟩)
    have := (card_le_card hcov).trans (card_union_le _ _); omega
  have hS0_anc0 : ∀ t ∈ S0, o F L t = 5 ∧ (thru (Anc F L) t).card = 0 := by
    intro t ht
    have hle5 := d6_eq4_Tdeg5 g h6 hd4 hNTH hNTL hNTeq (mem_inter.1 ht).2
    have hge5 := ho5 t (mem_inter.1 ht).1
    omega
  set Y := (univ \ L) \ S0
  have hS0_sub : S0 ⊆ univ \ L := fun x hx => (mem_filter.1 (mem_inter.1 hx).1).1
  have hAnc_Y : ∀ N ∈ Anc F L, N \ L ⊆ Y := by
    intro N hNA z hz
    refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩, fun hzS => ?_⟩
    have h0 := (hS0_anc0 z hzS).2
    have hpos : 0 < (thru (Anc F L) z).card :=
      card_pos.2 ⟨N, mem_thru.2 ⟨hNA, (mem_sdiff.1 hz).1⟩⟩
    omega
  have hr_Y : ∀ a ∈ L, 2 * r F L a ≤ Y.card := by
    intro a haL
    set Ta := thru (Anc F L) a
    have hpd : (Ta : Set Line).PairwiseDisjoint (fun N => N \ L) := by
      intro M hM N hN ne; rw [Function.onFun, disjoint_left]; intro z hzM hzN
      exact ne (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1
        (fun e : a = z => (mem_sdiff.1 hzM).2 (e ▸ haL)) (mem_thru.1 hM).2 (mem_sdiff.1 hzM).1
        (mem_thru.1 hN).2 (mem_sdiff.1 hzN).1)
    have hbi : Ta.biUnion (fun N => N \ L) ⊆ Y := fun z hz => by
      obtain ⟨N, hNT, hzN⟩ := mem_biUnion.1 hz; exact hAnc_Y N (mem_thru.1 hNT).1 hzN
    have hlow : Ta.card * 2 ≤ ∑ N ∈ Ta, (N \ L).card :=
      card_nsmul_le_sum Ta (fun N => (N \ L).card) 2
        (fun N hN => (mem_filter.1 (mem_thru.1 hN).1).2.2.2)
    have hup := card_le_card hbi; rw [card_biUnion hpd] at hup
    have hTeq : Ta.card = r F L a := rfl
    omega
  obtain ⟨t0, ht0S0⟩ := card_pos.1 hS0_ge1
  obtain ⟨-, a0, ha0L, -, hneed0⟩ := mem_filter.1 (mem_inter.1 ht0S0).1
  have hr0 : 2 ≤ r F L a0 := by have := (hS0_anc0 t0 ht0S0).1; unfold need at hneed0; omega
  have hS0_le3 : S0.card ≤ 3 := (card_le_card inter_subset_right).trans (by omega)
  have hS0_cases : S0.card = 1 ∨ S0.card = 2 ∨ S0.card = 3 := by omega
  rcases hS0_cases with hs1 | hs2 | hs3
  · have hD6_sub_Pi : D6 F L ⊆ Pi F L := by
      have hsub : Pi F L ∩ D6 F L ⊆ D6 F L := inter_subset_right
      have hcov : Pi F L ⊆ S0 ∪ (Pi F L ∩ D6 F L) := fun x hx =>
        if h : x ∈ D6 F L then mem_union_right _ (mem_inter.2 ⟨hx, h⟩)
        else mem_union_left _ (mem_inter.2 ⟨hx, mem_sdiff.2 ⟨(mem_filter.1 hx).1, h⟩⟩)
      have h4' : 4 ≤ (Pi F L ∩ D6 F L).card := by
        have := (card_le_card hcov).trans (card_union_le _ _); omega
      have heq : Pi F L ∩ D6 F L = D6 F L := eq_of_subset_of_card_le hsub (by omega)
      rw [← heq]; exact inter_subset_left
    have hD6_anc1 : ∀ v ∈ D6 F L, (thru (Anc F L) v).card = 1 := by
      intro v hvD
      have hvPi := hD6_sub_Pi hvD
      have hvL : v ∉ L := (mem_sdiff.1 (hD6sub hvD)).2
      have hb := outside_budget g hvL; rw [hseven] at hb
      have hge5 := ho5 v hvPi
      have hpos : 1 ≤ (thru (Anc F L) v).card := by
        by_contra h0
        have ho6 : o F L v = 6 := by have hdeg6 := (mem_filter.1 hvD).2; omega
        have hnc0 : ¬ covered F L a0 v := by
          rintro ⟨N, hNA, -, hvN⟩
          have : 1 ≤ (thru (Anc F L) v).card := card_pos.2 ⟨N, mem_thru.2 ⟨hNA, hvN⟩⟩
          omega
        have hdem : (a0, v) ∈ demand F L :=
          mem_filter.2 ⟨mem_product.2 ⟨ha0L, hD6sub hvD⟩, show 0 < r F L a0 by omega, hnc0⟩
        have hle1 := need_le_one_of_K_eq_zero hK hdem
        unfold need at hle1; omega
      omega
    have hAnc_hit_D6 : ∀ N ∈ Anc F L, ¬ Disjoint (N \ L) (D6 F L) := by
      intro N hNA hdisj
      have hN_sub_T : N \ L ⊆ T := fun z hz =>
        mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩, disjoint_left.1 hdisj hz⟩
      have hN2 : 2 ≤ (N \ L).card := (mem_filter.1 hNA).2.2.2
      obtain ⟨p, hpN, q, hqN, hpq⟩ := one_lt_card.1 (by omega : 1 < (N \ L).card)
      have hpT : p ∈ NT := (mem_sdiff.1 (hNTeq.symm ▸ hN_sub_T hpN)).1
      have hqT : q ∈ NT := (mem_sdiff.1 (hNTeq.symm ▸ hN_sub_T hqN)).1
      have hEq : N = NT := g.eq (mem_filter.1 hNA).1 (mem_filter.1 hNTH).1 hpq
        (mem_sdiff.1 hpN).1 (mem_sdiff.1 hqN).1 hpT hqT
      have ht0N : t0 ∈ N := hEq.symm ▸ (mem_sdiff.1 (hNTeq.symm ▸ (mem_inter.1 ht0S0).2)).1
      have hpos : 1 ≤ (thru (Anc F L) t0).card := card_pos.2 ⟨N, mem_thru.2 ⟨hNA, ht0N⟩⟩
      have h0 := (hS0_anc0 t0 ht0S0).2; omega
    have hAnc_le4 : (Anc F L).card ≤ 4 := by
      have hcov : Anc F L ⊆ (D6 F L).biUnion (fun v => thru (Anc F L) v) := by
        intro N hNA
        obtain ⟨v, hvN, hvD⟩ := not_disjoint_iff.1 (hAnc_hit_D6 N hNA)
        exact mem_biUnion.2 ⟨v, hvD, mem_thru.2 ⟨hNA, (mem_sdiff.1 hvN).1⟩⟩
      have h1 := (card_le_card hcov).trans card_biUnion_le
      have h2 : ∑ v ∈ D6 F L, (thru (Anc F L) v).card = 4 := by
        rw [sum_congr rfl hD6_anc1, sum_const, hd4]; simp
      omega
    obtain ⟨N0, hN0⟩ := card_pos.1 (by unfold r at hr0; omega : 0 < (thru (Anc F L) a0).card)
    obtain ⟨v0, hv0N0, hv0D⟩ := not_disjoint_iff.1 (hAnc_hit_D6 N0 (mem_thru.1 hN0).1)
    have hv0cov : covered F L a0 v0 :=
      ⟨N0, (mem_thru.1 hN0).1, (mem_thru.1 hN0).2, (mem_sdiff.1 hv0N0).1⟩
    have hv0o5 : o F L v0 ≤ 5 := by
      have h1 := hD6_anc1 v0 hv0D
      have hb := outside_budget g (mem_sdiff.1 (hD6sub hv0D)).2; rw [hseven] at hb; omega
    obtain ⟨-, a1, ha1L, hdem1, hneed1⟩ := mem_filter.1 (hD6_sub_Pi hv0D)
    have ha10 : a1 ≠ a0 := fun e => (mem_filter.1 hdem1).2.2 (e ▸ hv0cov)
    have hr1 : 2 ≤ r F L a1 := by unfold need at hneed1; omega
    have hsum_le4 : ∑ a ∈ L, r F L a ≤ 4 := by rw [← anc_card_eq_sum_r g hL]; exact hAnc_le4
    have hU_sub : L.filter (fun a => 0 < r F L a) ⊆ {a0, a1} := by
      intro a ha
      obtain ⟨haL, hrpos⟩ := mem_filter.1 ha
      by_contra hnot
      have ha_ne0 : a ≠ a0 := fun e => hnot (e ▸ mem_insert_self _ _)
      have ha_ne1 : a ≠ a1 := fun e => hnot (e ▸ mem_insert_of_mem (mem_singleton_self _))
      have hsub3 : ({a, a0, a1} : Finset P) ⊆ L := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hle := sum_le_sum_of_subset (f := r F L) hsub3
      rw [sum_insert (by simp only [mem_insert, mem_singleton]; tauto), sum_pair ha10.symm] at hle
      omega
    have hc := (card_le_card hU_sub).trans (by rw [card_pair ha10.symm])
    unfold u at hu3; omega
  · have hY5 : Y.card = 5 := by rw [card_sdiff_of_subset hS0_sub, hseven, hs2]
    have hr0_eq : r F L a0 = 2 := by have := hr_Y a0 ha0L; omega
    set Cov0 := (thru (Anc F L) a0).biUnion (fun N => N \ L)
    have hCov0_sub : Cov0 ⊆ Y := fun z hz => by
      obtain ⟨N, hNT, hzN⟩ := mem_biUnion.1 hz; exact hAnc_Y N (mem_thru.1 hNT).1 hzN
    have hCov0_ge4 : 4 ≤ Cov0.card := by
      have hpd : (thru (Anc F L) a0 : Set Line).PairwiseDisjoint (fun N => N \ L) := by
        intro M hM N hN ne; rw [Function.onFun, disjoint_left]; intro z hzM hzN
        exact ne (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1
          (fun e : a0 = z => (mem_sdiff.1 hzM).2 (e ▸ ha0L)) (mem_thru.1 hM).2 (mem_sdiff.1 hzM).1
          (mem_thru.1 hN).2 (mem_sdiff.1 hzN).1)
      rw [card_biUnion hpd]
      have hlow : (thru (Anc F L) a0).card * 2 ≤ ∑ N ∈ thru (Anc F L) a0, (N \ L).card :=
        card_nsmul_le_sum (thru (Anc F L) a0) (fun N => (N \ L).card) 2
          (fun N hN => (mem_filter.1 (mem_thru.1 hN).1).2.2.2)
      have h2 : (thru (Anc F L) a0).card = 2 := hr0_eq
      omega
    have hPiD_ge3 : 3 ≤ (Pi F L ∩ D6 F L).card := by
      have hcov : Pi F L ⊆ S0 ∪ (Pi F L ∩ D6 F L) := fun x hx =>
        if h : x ∈ D6 F L then mem_union_right _ (mem_inter.2 ⟨hx, h⟩)
        else mem_union_left _ (mem_inter.2 ⟨hx, mem_sdiff.2 ⟨(mem_filter.1 hx).1, h⟩⟩)
      have := (card_le_card hcov).trans (card_union_le _ _); omega
    set Z := Cov0 ∩ (Pi F L ∩ D6 F L)
    have hZ_ge2 : 2 ≤ Z.card := by
      have hu : (Cov0 ∪ (Pi F L ∩ D6 F L)).card + Z.card = Cov0.card + (Pi F L ∩ D6 F L).card :=
        card_union_add_card_inter Cov0 (Pi F L ∩ D6 F L)
      have hsubY : Cov0 ∪ (Pi F L ∩ D6 F L) ⊆ Y := union_subset hCov0_sub (fun x hx =>
        mem_sdiff.2 ⟨hD6sub (mem_inter.1 hx).2, fun h => (mem_sdiff.1 (mem_inter.1 h).2).2 (mem_inter.1 hx).2⟩)
      have hle5 := (card_le_card hsubY).trans (by omega : Y.card ≤ 5)
      omega
    obtain ⟨v0, hv0Z⟩ := card_pos.1 (by omega : 0 < Z.card)
    have hv0Pi : v0 ∈ Pi F L := (mem_inter.1 (mem_inter.1 hv0Z).2).1
    have hv0D : v0 ∈ D6 F L := (mem_inter.1 (mem_inter.1 hv0Z).2).2
    have hcov0_of : ∀ z ∈ Z, covered F L a0 z := fun z hz => by
      obtain ⟨N, hNT, hzN⟩ := mem_biUnion.1 (mem_inter.1 hz).1
      exact ⟨N, (mem_thru.1 hNT).1, (mem_thru.1 hNT).2, (mem_sdiff.1 hzN).1⟩
    have hZ_no_other : ∀ z ∈ Z, ∀ a ∈ L, a ≠ a0 → ¬ covered F L a z := by
      intro z hz a haL ha0 hcov
      have hzL : z ∉ L := (mem_sdiff.1 (hD6sub (mem_inter.1 (mem_inter.1 hz).2).2)).2
      have hsub : ({a0, a} : Finset P) ⊆ L.filter (fun b => covered F L b z) := by
        intro b hb; rcases mem_insert.1 hb with rfl | hb
        · exact mem_filter.2 ⟨ha0L, hcov0_of z hz⟩
        · rw [mem_singleton.1 hb]; exact mem_filter.2 ⟨haL, hcov⟩
      have hc := (card_le_card hsub).trans (covered_anchors_le_anc_deg g hL (Subset.refl L))
      rw [card_pair ha0.symm] at hc
      have hb := outside_budget g hzL; rw [hseven] at hb
      have hge5 := ho5 z (mem_inter.1 (mem_inter.1 hz).2).1
      omega
    have hv0o5 : o F L v0 ≤ 5 := by
      obtain ⟨N, hNA, -, hv0N⟩ := hcov0_of v0 hv0Z
      have h1 : 1 ≤ (thru (Anc F L) v0).card := card_pos.2 ⟨N, mem_thru.2 ⟨hNA, hv0N⟩⟩
      have hb := outside_budget g (mem_sdiff.1 (hD6sub hv0D)).2; rw [hseven] at hb; omega
    obtain ⟨-, a1, ha1L, hdem1, hneed1⟩ := mem_filter.1 hv0Pi
    have ha10 : a1 ≠ a0 := fun e => (mem_filter.1 hdem1).2.2 (e ▸ hcov0_of v0 hv0Z)
    have hr1 : 2 ≤ r F L a1 := by unfold need at hneed1; omega
    set T1 := thru (Anc F L) a1
    have hpd1 : (T1 : Set Line).PairwiseDisjoint (fun N => N \ L) := by
      intro M hM N hN ne; rw [Function.onFun, disjoint_left]; intro z hzM hzN
      exact ne (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1
        (fun e : a1 = z => (mem_sdiff.1 hzM).2 (e ▸ ha1L)) (mem_thru.1 hM).2 (mem_sdiff.1 hzM).1
        (mem_thru.1 hN).2 (mem_sdiff.1 hzN).1)
    have hbi1 : T1.biUnion (fun N => N \ L) ⊆ Y \ Z := by
      intro z hz
      obtain ⟨N, hNT, hzN⟩ := mem_biUnion.1 hz
      exact mem_sdiff.2 ⟨hAnc_Y N (mem_thru.1 hNT).1 hzN, fun hzZ =>
        hZ_no_other z hzZ a1 ha1L ha10 ⟨N, (mem_thru.1 hNT).1, (mem_thru.1 hNT).2, (mem_sdiff.1 hzN).1⟩⟩
    have hZ_subY : Z ⊆ Y := inter_subset_left.trans hCov0_sub
    have hlow1 : T1.card * 2 ≤ ∑ N ∈ T1, (N \ L).card :=
      card_nsmul_le_sum T1 (fun N => (N \ L).card) 2
        (fun N hN => (mem_filter.1 (mem_thru.1 hN).1).2.2.2)
    have hup1 := card_le_card hbi1
    rw [card_biUnion hpd1, card_sdiff_of_subset hZ_subY, hY5] at hup1
    have hT1ge : 2 ≤ T1.card := hr1
    omega
  · have hY4 : Y.card = 4 := by rw [card_sdiff_of_subset hS0_sub, hseven, hs3]
    have hr2_cov_Y : ∀ a ∈ L, r F L a = 2 → ∀ y ∈ Y, covered F L a y := by
      intro a haL hra2 y hyY
      set Ta := thru (Anc F L) a
      have hpd : (Ta : Set Line).PairwiseDisjoint (fun N => N \ L) := by
        intro M hM N hN ne; rw [Function.onFun, disjoint_left]; intro z hzM hzN
        exact ne (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1
          (fun e : a = z => (mem_sdiff.1 hzM).2 (e ▸ haL)) (mem_thru.1 hM).2 (mem_sdiff.1 hzM).1
          (mem_thru.1 hN).2 (mem_sdiff.1 hzN).1)
      have hbi : Ta.biUnion (fun N => N \ L) ⊆ Y := fun z hz => by
        obtain ⟨N, hNT, hzN⟩ := mem_biUnion.1 hz; exact hAnc_Y N (mem_thru.1 hNT).1 hzN
      have hlow : Ta.card * 2 ≤ ∑ N ∈ Ta, (N \ L).card :=
        card_nsmul_le_sum Ta (fun N => (N \ L).card) 2
          (fun N hN => (mem_filter.1 (mem_thru.1 hN).1).2.2.2)
      have heq : Ta.biUnion (fun N => N \ L) = Y := by
        apply eq_of_subset_of_card_le hbi
        rw [card_biUnion hpd]; have : Ta.card = 2 := hra2; omega
      obtain ⟨N, hNT, hyN⟩ := mem_biUnion.1 (heq.symm ▸ hyY)
      exact ⟨N, (mem_thru.1 hNT).1, (mem_thru.1 hNT).2, (mem_sdiff.1 hyN).1⟩
    have hD6_noPi : ∀ v ∈ D6 F L, v ∉ Pi F L := by
      intro v hvD hvPi
      have hvY : v ∈ Y := mem_sdiff.2 ⟨hD6sub hvD, fun h => (mem_sdiff.1 (mem_inter.1 h).2).2 hvD⟩
      have hcov0 := hr2_cov_Y a0 ha0L (by have := hr_Y a0 ha0L; omega) v hvY
      obtain ⟨N0, hN0A, -, hvN0⟩ := hcov0
      have hvo5 : o F L v ≤ 5 := by
        have h1 : 1 ≤ (thru (Anc F L) v).card := card_pos.2 ⟨N0, mem_thru.2 ⟨hN0A, hvN0⟩⟩
        have hb := outside_budget g (mem_sdiff.1 (hD6sub hvD)).2; rw [hseven] at hb; omega
      obtain ⟨-, a1, ha1L, hdem1, hneed1⟩ := mem_filter.1 hvPi
      have hr1 : r F L a1 = 2 := by have := hr_Y a1 ha1L; unfold need at hneed1; omega
      exact (mem_filter.1 hdem1).2.2 (hr2_cov_Y a1 ha1L hr1 v hvY)
    have hPi_sub_S0 : Pi F L ⊆ S0 := fun x hx =>
      mem_inter.2 ⟨hx, mem_sdiff.2 ⟨(mem_filter.1 hx).1, fun hD => hD6_noPi x hD hx⟩⟩
    have := card_le_card hPi_sub_S0
    omega

private theorem d6_eq4_colorable_of_all_pm_shared (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hK : K F L = 0) (hu : 0 < u F L) (hu5 : u F L ≤ 5) (hd4 : (D6 F L).card = 4)
    {a1 a2 a3 : P} (ha1L : a1 ∈ L) (ha2L : a2 ∈ L) (ha3L : a3 ∈ L)
    (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha23 : a2 ≠ a3)
    (hcov_in_D6 : ∀ a ∈ ({a1, a2, a3} : Finset P), ∀ v ∈ D6 F L,
      ∃ M ∈ Anc F L, a ∈ M ∧ v ∈ M ∧ M \ L ⊆ D6 F L) :
    EFL13Completion.Colorable F := by
  classical
  have hseven := card_outside_seven h6
  have hD6sub : D6 F L ⊆ univ \ L := filter_subset _ _
  set T := (univ \ L) \ D6 F L
  have hT3 : T.card = 3 := by rw [card_sdiff_of_subset hD6sub, hseven, hd4]
  have hPi_sub_T : Pi F L ⊆ T := by
    intro x hxPi
    refine mem_sdiff.2 ⟨(mem_filter.1 hxPi).1, fun hxD => ?_⟩
    have hsub3 : ({a1, a2, a3} : Finset P) ⊆ L.filter (fun a => covered F L a x) := by
      intro a ha
      obtain ⟨M, hMA, haM, hxM, -⟩ := hcov_in_D6 a ha x hxD
      have haL : a ∈ L := by
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> assumption
      exact mem_filter.2 ⟨haL, M, hMA, haM, hxM⟩
    have hc := (card_le_card hsub3).trans (covered_anchors_le_anc_deg g hL (Subset.refl L))
    rw [card_insert_of_notMem (by simp [ha12, ha13]), card_pair ha23] at hc
    have hb := outside_budget g (mem_sdiff.1 (hD6sub hxD)).2; rw [hseven] at hb
    have ho4 := pi_o_ge_four g h6 hxPi
    omega
  set R_anc := (L.filter (fun a => 0 < r F L a)) \ {a1, a2, a3}
  have hR_le2 : R_anc.card ≤ 2 := by
    obtain ⟨v0, hv0D⟩ := card_pos.1 (by omega : 0 < (D6 F L).card)
    have hsub3 : ({a1, a2, a3} : Finset P) ⊆ L.filter (fun a => 0 < r F L a) := by
      intro a ha
      obtain ⟨M, hMA, haM, -, -⟩ := hcov_in_D6 a ha v0 hv0D
      have haL : a ∈ L := by
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> assumption
      exact mem_filter.2 ⟨haL, card_pos.2 ⟨M, mem_thru.2 ⟨hMA, haM⟩⟩⟩
    rw [card_sdiff_of_subset hsub3,
      card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; tauto), card_pair ha23]
    unfold u at hu; omega
  -- Geen enkele verankerde lijn tussen v ∈ D6 en t ∈ T kan anker a1, a2 of a3 hebben!
  have hanc_in_R : ∀ {v t a : P} {N : Line}, v ∈ D6 F L → t ∈ T → N ∈ Anc F L →
      a ∈ N → a ∈ L → v ∈ N → t ∈ N → a ∈ R_anc := by
    intro v t a N hvD htT hNA haN haL hvN htN
    refine mem_sdiff.2 ⟨mem_filter.2 ⟨haL, card_pos.2 ⟨N, mem_thru.2 ⟨hNA, haN⟩⟩⟩, fun ha3 => ?_⟩
    obtain ⟨M, hMA, haM, hvM, hMsub⟩ := hcov_in_D6 a ha3 v hvD
    have hEq := g.eq (mem_filter.1 hNA).1 (mem_filter.1 hMA).1
      (fun e : a = v => (mem_sdiff.1 (hD6sub hvD)).2 (e ▸ haL)) haN hvN haM hvM
    have htM : t ∈ M \ L := mem_sdiff.2 ⟨hEq ▸ htN, (mem_sdiff.1 (mem_sdiff.1 htT).1).2⟩
    exact (mem_sdiff.1 htT).2 (hMsub htM)
  have hdeg_T : ∀ t ∈ T, 2 ≤ ((D6 F L).filter (fun v => ({t, v} : Line) ∈ Out F L)).card := by
    intro t htT
    have htL : t ∉ L := (mem_sdiff.1 (mem_sdiff.1 htT).1).2
    have hmiss : ((D6 F L).filter (fun v => ({t, v} : Line) ∉ Out F L)).card ≤ R_anc.card := by
      apply countVia _ R_anc (fun v a => ∃ N ∈ Anc F L, a ∈ N ∧ t ∈ N ∧ v ∈ N)
      · intro v hv
        obtain ⟨hvD, hnotO⟩ := mem_filter.1 hv
        have hvt : v ≠ t := fun e => (mem_sdiff.1 htT).2 (e ▸ hvD)
        obtain ⟨N, hNH, hNL, hNeq⟩ := d6_pair_line g h6 hvD htL hvt
        rcases hp_cases hNH with rfl | hNA | hNO
        · exact (hNL rfl).elim
        · obtain ⟨a, haN, haL⟩ := not_disjoint_iff.1 (mem_filter.1 hNA).2.2.1
          have hvN : v ∈ N := (mem_sdiff.1 (hNeq ▸ mem_insert_self _ _)).1
          have htN : t ∈ N := (mem_sdiff.1 (hNeq ▸ mem_insert_of_mem (mem_singleton_self _))).1
          exact ⟨a, hanc_in_R hvD htT hNA haN haL hvN htN, N, hNA, haN, htN, hvN⟩
        · exfalso; apply hnotO
          have hEq : ({t, v} : Line) = N := by
            rw [← out_sdiff hNO, hNeq]; ext z; simp only [mem_insert, mem_singleton]; tauto
          rw [hEq]; exact hNO
      · intro w1 hw1 w2 hw2 a haR ⟨N1, hN1A, haN1, htN1, hw1N1⟩ ⟨N2, hN2A, haN2, htN2, hw2N2⟩
        have haL := (mem_filter.1 (mem_sdiff.1 haR).1).1
        have hEq := g.eq (mem_filter.1 hN1A).1 (mem_filter.1 hN2A).1
          (fun e : a = t => htL (e ▸ haL)) haN1 htN1 haN2 htN2
        have hw1D := (mem_filter.1 hw1).1
        have hN1H : N1 ∈ Hp F L := mem_filter.2 ⟨(mem_filter.1 hN1A).1, Or.inr (mem_filter.1 hN1A).2.2.2⟩
        have hN12 := d6_all_pairs g h6 hw1D hN1H (mem_filter.1 hN1A).2.1 hw1N1
        have hw1t : w1 ≠ t := fun e => (mem_sdiff.1 htT).2 (e ▸ hw1D)
        have hsub : ({t, w1} : Finset P) ⊆ N1 \ L := by
          intro z hz; rcases mem_insert.1 hz with rfl | hz
          · exact mem_sdiff.2 ⟨htN1, htL⟩
          · rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hw1N1, (mem_sdiff.1 (hD6sub hw1D)).2⟩
        have hN1eq : N1 \ L = {t, w1} := (eq_of_subset_of_card_le hsub (by rw [hN12, card_pair hw1t.symm])).symm
        have hw2_in : w2 ∈ N1 \ L := mem_sdiff.2 ⟨hEq.symm ▸ hw2N2, (mem_sdiff.1 (hD6sub (mem_filter.1 hw2).1)).2⟩
        rw [hN1eq] at hw2_in
        rcases mem_insert.1 hw2_in with h | h
        · exact ((mem_sdiff.1 htT).2 (h ▸ (mem_filter.1 hw2).1)).elim
        · exact (mem_singleton.1 h).symm
    have hsp := card_filter_add_card_filter_not (s := D6 F L) (fun v => ({t, v} : Line) ∈ Out F L)
    omega
  have hdeg_D : ∀ v ∈ D6 F L, 1 ≤ (T.filter (fun t => ({t, v} : Line) ∈ Out F L)).card := by
    intro v hvD
    have hvL : v ∉ L := (mem_sdiff.1 (hD6sub hvD)).2
    have hmiss : (T.filter (fun t => ({t, v} : Line) ∉ Out F L)).card ≤ R_anc.card := by
      apply countVia _ R_anc (fun t a => ∃ N ∈ Anc F L, a ∈ N ∧ t ∈ N ∧ v ∈ N)
      · intro t ht
        obtain ⟨htT, hnotO⟩ := mem_filter.1 ht
        have htL : t ∉ L := (mem_sdiff.1 (mem_sdiff.1 htT).1).2
        have hvt : v ≠ t := fun e => (mem_sdiff.1 htT).2 (e ▸ hvD)
        obtain ⟨N, hNH, hNL, hNeq⟩ := d6_pair_line g h6 hvD htL hvt
        rcases hp_cases hNH with rfl | hNA | hNO
        · exact (hNL rfl).elim
        · obtain ⟨a, haN, haL⟩ := not_disjoint_iff.1 (mem_filter.1 hNA).2.2.1
          have hvN : v ∈ N := (mem_sdiff.1 (hNeq ▸ mem_insert_self _ _)).1
          have htN : t ∈ N := (mem_sdiff.1 (hNeq ▸ mem_insert_of_mem (mem_singleton_self _))).1
          exact ⟨a, hanc_in_R hvD htT hNA haN haL hvN htN, N, hNA, haN, htN, hvN⟩
        · exfalso; apply hnotO
          have hEq : ({t, v} : Line) = N := by
            rw [← out_sdiff hNO, hNeq]; ext z; simp only [mem_insert, mem_singleton]; tauto
          rw [hEq]; exact hNO
      · intro t1 ht1 t2 ht2 a haR ⟨N1, hN1A, haN1, ht1N1, hvN1⟩ ⟨N2, hN2A, haN2, ht2N2, hvN2⟩
        have haL := (mem_filter.1 (mem_sdiff.1 haR).1).1
        have hEq := g.eq (mem_filter.1 hN1A).1 (mem_filter.1 hN2A).1
          (fun e : a = v => hvL (e ▸ haL)) haN1 hvN1 haN2 hvN2
        have ht1T := (mem_filter.1 ht1).1
        have ht1L : t1 ∉ L := (mem_sdiff.1 (mem_sdiff.1 ht1T).1).2
        have hN1H : N1 ∈ Hp F L := mem_filter.2 ⟨(mem_filter.1 hN1A).1, Or.inr (mem_filter.1 hN1A).2.2.2⟩
        have hN12 := d6_all_pairs g h6 hvD hN1H (mem_filter.1 hN1A).2.1 hvN1
        have hvt1 : v ≠ t1 := fun e => (mem_sdiff.1 ht1T).2 (e ▸ hvD)
        have hsub : ({v, t1} : Finset P) ⊆ N1 \ L := by
          intro z hz; rcases mem_insert.1 hz with rfl | hz
          · exact mem_sdiff.2 ⟨hvN1, hvL⟩
          · rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨ht1N1, ht1L⟩
        have hN1eq : N1 \ L = {v, t1} := (eq_of_subset_of_card_le hsub (by rw [hN12, card_pair hvt1])).symm
        have ht2_in : t2 ∈ N1 \ L := mem_sdiff.2 ⟨hEq.symm ▸ ht2N2, (mem_sdiff.1 (mem_sdiff.1 (mem_filter.1 ht2).1).1).2⟩
        rw [hN1eq] at ht2_in
        rcases mem_insert.1 ht2_in with h | h
        · exact ((mem_sdiff.1 (mem_filter.1 ht2).1).2 (h ▸ hvD)).elim
        · exact (mem_singleton.1 h).symm
    have hsp := card_filter_add_card_filter_not (s := T) (fun t => ({t, v} : Line) ∈ Out F L)
    omega
  obtain ⟨t1, ht1T⟩ := card_pos.1 (by omega : 0 < T.card)
  obtain ⟨t2, t3, ht23, hTer⟩ := card_eq_two.1
    (by rw [card_erase_of_mem ht1T, hT3] : (T.erase t1).card = 2)
  have ht2T : t2 ∈ T := mem_of_mem_erase (hTer ▸ mem_insert_self t2 {t3})
  have ht3T : t3 ∈ T := mem_of_mem_erase (hTer ▸ mem_insert_of_mem (mem_singleton_self t3))
  have ht12 : t1 ≠ t2 := (ne_of_mem_erase (hTer ▸ mem_insert_self t2 {t3})).symm
  have ht13 : t1 ≠ t3 := (ne_of_mem_erase (hTer ▸ mem_insert_of_mem (mem_singleton_self t3))).symm
  have hTD_ne : ∀ t ∈ T, ∀ v ∈ D6 F L, t ≠ v := fun t ht v hv e => (mem_sdiff.1 ht).2 (e ▸ hv)
  have hfinish_bip : ∀ {w1 w2 w3 : P}, w1 ∈ D6 F L → w2 ∈ D6 F L → w3 ∈ D6 F L →
      w1 ≠ w2 → w1 ≠ w3 → w2 ≠ w3 →
      ({t1, w1} : Line) ∈ Out F L → ({t2, w2} : Line) ∈ Out F L → ({t3, w3} : Line) ∈ Out F L →
      EFL13Completion.Colorable F := by
    intro w1 w2 w3 hw1D hw2D hw3D hw12 hw13 hw23 he1 he2 he3
    have d12 : Disjoint ({t1, w1} : Line) {t2, w2} :=
      disj_pair ht12 (hTD_ne t1 ht1T w2 hw2D) (hTD_ne t2 ht2T w1 hw1D).symm hw12
    have d13 : Disjoint ({t1, w1} : Line) {t3, w3} :=
      disj_pair ht13 (hTD_ne t1 ht1T w3 hw3D) (hTD_ne t3 ht3T w1 hw1D).symm hw13
    have d23 : Disjoint ({t2, w2} : Line) {t3, w3} :=
      disj_pair ht23 (hTD_ne t2 ht2T w3 hw3D) (hTD_ne t3 ht3T w2 hw2D).symm hw23
    refine colorable_of_d0_le2 g hL h6 hK hu hu5 {{t1, w1}, {t2, w2}, {t3, w3}} ?_
      (match_three d12 d13 d23) ?_ ?_
    · intro M hM; simp only [mem_insert, mem_singleton] at hM
      rcases hM with rfl | rfl | rfl <;> assumption
    · intro x hxPi
      have hxT := hPi_sub_T hxPi
      by_cases e1 : x = t1
      · rw [e1]; exact ⟨{t1, w1}, mem_insert_self _ _, mem_insert_self _ _⟩
      · have hx23 : x ∈ ({t2, t3} : Finset P) := hTer ▸ mem_erase.2 ⟨e1, hxT⟩
        rcases mem_insert.1 hx23 with hx2 | hx23
        · rw [hx2]; exact ⟨{t2, w2}, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩
        · rw [mem_singleton.1 hx23]
          exact ⟨{t3, w3}, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), mem_insert_self _ _⟩
    · have hsub : (D6 F L).filter (fun x => ∀ M ∈ ({{t1, w1}, {t2, w2}, {t3, w3}} : Finset Line), x ∉ M) ⊆
          D6 F L \ {w1, w2, w3} := by
        intro x hx
        obtain ⟨hxD, hno⟩ := mem_filter.1 hx
        refine mem_sdiff.2 ⟨hxD, ?_⟩
        simp only [mem_insert, mem_singleton]; rintro (hxw | hxw | hxw)
        · rw [hxw] at hno
          exact hno {t1, w1} (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
        · rw [hxw] at hno
          exact hno {t2, w2} (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_of_mem (mem_singleton_self _))
        · rw [hxw] at hno
          exact hno {t3, w3} (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
            (mem_insert_of_mem (mem_singleton_self _))
      have hsub3 : ({w1, w2, w3} : Finset P) ⊆ D6 F L := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hc := card_le_card hsub
      rw [card_sdiff_of_subset hsub3, hd4,
        card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; tauto), card_pair hw23] at hc
      omega
  obtain ⟨w1, hw1⟩ := card_pos.1 (by have := hdeg_T t1 ht1T; omega :
    0 < ((D6 F L).filter (fun v => ({t1, v} : Line) ∈ Out F L)).card)
  obtain ⟨hw1D, he1⟩ := mem_filter.1 hw1
  have h2_er : 0 < (((D6 F L).filter (fun v => ({t2, v} : Line) ∈ Out F L)).erase w1).card := by
    have := hdeg_T t2 ht2T
    by_cases h : w1 ∈ (D6 F L).filter (fun v => ({t2, v} : Line) ∈ Out F L)
    · rw [card_erase_of_mem h]; omega
    · rw [erase_eq_of_notMem h]; omega
  obtain ⟨w2, hw2⟩ := card_pos.1 h2_er
  have hw12 : w1 ≠ w2 := (ne_of_mem_erase hw2).symm
  obtain ⟨hw2D, he2⟩ := mem_filter.1 (mem_of_mem_erase hw2)
  by_cases hex3 : ∃ w3 ∈ (D6 F L).filter (fun v => ({t3, v} : Line) ∈ Out F L), w3 ≠ w1 ∧ w3 ≠ w2
  · obtain ⟨w3, hw3, hw31, hw32⟩ := hex3
    exact hfinish_bip hw1D hw2D (mem_filter.1 hw3).1 hw12 hw31.symm hw32.symm he1 he2 (mem_filter.1 hw3).2
  · push Not at hex3
    have hN3_sub : (D6 F L).filter (fun v => ({t3, v} : Line) ∈ Out F L) ⊆ {w1, w2} := by
      intro v hv
      by_cases e1 : v = w1
      · rw [e1]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton.2 (hex3 v hv e1))
    have hN3_eq : (D6 F L).filter (fun v => ({t3, v} : Line) ∈ Out F L) = {w1, w2} :=
      eq_of_subset_of_card_le hN3_sub (by rw [card_pair hw12]; exact hdeg_T t3 ht3T)
    have hw1_in : w1 ∈ (D6 F L).filter (fun v => ({t3, v} : Line) ∈ Out F L) :=
      hN3_eq.symm ▸ mem_insert_self w1 {w2}
    have hw2_in : w2 ∈ (D6 F L).filter (fun v => ({t3, v} : Line) ∈ Out F L) :=
      hN3_eq.symm ▸ mem_insert_of_mem (mem_singleton_self w2)
    have he31 : ({t3, w1} : Line) ∈ Out F L := (mem_filter.1 hw1_in).2
    have he32 : ({t3, w2} : Line) ∈ Out F L := (mem_filter.1 hw2_in).2
    have hsub12 : ({w1, w2} : Finset P) ⊆ D6 F L := by
      intro z hz; rcases mem_insert.1 hz with rfl | hz
      · exact hw1D
      · rw [mem_singleton.1 hz]; exact hw2D
    obtain ⟨w3, hw3s⟩ := card_pos.1
      (by rw [card_sdiff_of_subset hsub12, hd4, card_pair hw12]; omega : 0 < (D6 F L \ {w1, w2}).card)
    obtain ⟨hw3D, hw3n⟩ := mem_sdiff.1 hw3s
    have hw31 : w3 ≠ w1 := fun e => hw3n (e ▸ mem_insert_self _ _)
    have hw32 : w3 ≠ w2 := fun e => hw3n (e ▸ mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨ts, hts⟩ := card_pos.1 (by have := hdeg_D w3 hw3D; omega :
      0 < (T.filter (fun t => ({t, w3} : Line) ∈ Out F L)).card)
    obtain ⟨htsT, he_sw3⟩ := mem_filter.1 hts
    by_cases e1 : ts = t1
    · rw [e1] at he_sw3
      exact hfinish_bip hw3D hw2D hw1D hw32 hw31 hw12.symm he_sw3 he2 he31
    · have hts23 : ts ∈ ({t2, t3} : Finset P) := hTer ▸ mem_erase.2 ⟨e1, htsT⟩
      rcases mem_insert.1 hts23 with e2 | hts3
      · rw [e2] at he_sw3
        exact hfinish_bip hw1D hw3D hw2D hw31.symm hw12 hw32 he1 he_sw3 he32
      · exfalso
        rw [mem_singleton.1 hts3] at he_sw3
        exact hw32 (hex3 w3 (mem_filter.2 ⟨hw3D, he_sw3⟩) hw31)

/-- **Hoofdstelling voor `|D6| = 4` (ruimte 22):** elke `c1`-ruimte met `(D6 F L).card = 4` is 13-kleurbaar. -/
theorem c1_colorable_d6_eq4 (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hK : K F L = 0) (hu : 0 < u F L) (hd4 : (D6 F L).card = 4) :
    EFL13Completion.Colorable F := by
  classical
  have hD6sub : D6 F L ⊆ univ \ L := filter_subset _ _
  obtain ⟨NT, hNTH, hNTL, hNTeq⟩ := d6_card_four_is_triple g h6 hd4
  obtain ⟨v1, hv1D⟩ := card_pos.1 (by omega : 0 < (D6 F L).card)
  obtain ⟨v2, hv2e⟩ := card_pos.1 (by rw [card_erase_of_mem hv1D, hd4]; omega : 0 < ((D6 F L).erase v1).card)
  obtain ⟨v3, v4, hv34, hDer2⟩ := card_eq_two.1
    (by rw [card_erase_of_mem hv2e, card_erase_of_mem hv1D, hd4] :
      (((D6 F L).erase v1).erase v2).card = 2)
  have hv2D : v2 ∈ D6 F L := mem_of_mem_erase hv2e
  have hv12 : v1 ≠ v2 := (ne_of_mem_erase hv2e).symm
  have hv3e : v3 ∈ (D6 F L).erase v1 := mem_of_mem_erase (hDer2 ▸ mem_insert_self v3 {v4})
  have hv4e : v4 ∈ (D6 F L).erase v1 := mem_of_mem_erase (hDer2 ▸ mem_insert_of_mem (mem_singleton_self v4))
  have hv3D : v3 ∈ D6 F L := mem_of_mem_erase hv3e
  have hv4D : v4 ∈ D6 F L := mem_of_mem_erase hv4e
  have hv13 : v1 ≠ v3 := (ne_of_mem_erase hv3e).symm
  have hv14 : v1 ≠ v4 := (ne_of_mem_erase hv4e).symm
  have hv23 : v2 ≠ v3 := (ne_of_mem_erase (hDer2 ▸ mem_insert_self v3 {v4})).symm
  have hv24 : v2 ≠ v4 := (ne_of_mem_erase (hDer2 ▸ mem_insert_of_mem (mem_singleton_self v4))).symm
  have hv2L : v2 ∉ L := (mem_sdiff.1 (hD6sub hv2D)).2
  have hv3L : v3 ∉ L := (mem_sdiff.1 (hD6sub hv3D)).2
  have hv4L : v4 ∉ L := (mem_sdiff.1 (hD6sub hv4D)).2
  have hD6_eq : D6 F L = {v1, v2, v3, v4} := by
    ext z; constructor
    · intro hz
      by_cases e1 : z = v1
      · rw [e1]; exact mem_insert_self _ _
      · by_cases e2 : z = v2
        · rw [e2]; exact mem_insert_of_mem (mem_insert_self _ _)
        · exact mem_insert_of_mem (mem_insert_of_mem
            (hDer2 ▸ mem_erase.2 ⟨e2, mem_erase.2 ⟨e1, hz⟩⟩))
    · intro hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨N12, hN12H, hN12L, hN12eq⟩ := d6_pair_line g h6 hv1D hv2L hv12
  obtain ⟨N34, hN34H, hN34L, hN34eq⟩ := d6_pair_line g h6 hv3D hv4L hv34
  obtain ⟨N13, hN13H, hN13L, hN13eq⟩ := d6_pair_line g h6 hv1D hv3L hv13
  obtain ⟨N24, hN24H, hN24L, hN24eq⟩ := d6_pair_line g h6 hv2D hv4L hv24
  obtain ⟨N14, hN14H, hN14L, hN14eq⟩ := d6_pair_line g h6 hv1D hv4L hv14
  obtain ⟨N23, hN23H, hN23L, hN23eq⟩ := d6_pair_line g h6 hv2D hv3L hv23
  by_cases hu4 : 4 ≤ u F L
  · obtain ⟨Ea, Eb, hEaO, hEbO, hdisj_ab, hab_eq⟩ :=
      d6_eq4_pm_out_of_u_ge4 g h6 hu4 hv12 hv13 hv14 hv23 hv24 hv34 hD6_eq
        hN12H hN12L hN12eq hN34H hN34L hN34eq hN13H hN13L hN13eq
        hN24H hN24L hN24eq hN14H hN14L hN14eq hN23H hN23L hN23eq
    exact d6_eq4_colorable_of_u_ge4 g hL h6 hK hu hd4 hu4 hNTH hNTL hNTeq hEaO hEbO hdisj_ab hab_eq
  · have hu3 : u F L ≤ 3 := by omega
    have hu5 : u F L ≤ 5 := by omega
    have hPi4 := d6_eq4_pi_le4_of_u_le3 g hL h6 hK hd4 hu3 hNTH hNTL hNTeq
    obtain ⟨M0, hM0_out, hM0_match, hM0_pi⟩ :=
      exists_out_matching_cover_le4 g h6 (Pi F L) (filter_subset _ _) hPi4
        (fun x hx => pi_o_ge_four g h6 hx)
    by_cases hD0_le2 : ((D6 F L).filter (fun x => ∀ M ∈ M0, x ∉ M)).card ≤ 2
    · exact colorable_of_d0_le2 g hL h6 hK hu hu5 M0 hM0_out hM0_match hM0_pi hD0_le2
    · have hK4_notM0 : ∀ E, E \ L ⊆ D6 F L → (E \ L).card = 2 → E ∉ insert L M0 := by
        intro E hEsub hE2 hE0
        rcases mem_insert.1 hE0 with rfl | hEM0
        · simp at hE2
        · have hdisj : Disjoint ((D6 F L).filter (fun x => ∀ M ∈ M0, x ∉ M)) (E \ L) := by
            rw [disjoint_left]; intro z hz1 hz2
            exact (mem_filter.1 hz1).2 E hEM0 (mem_sdiff.1 hz2).1
          have hsub : (D6 F L).filter (fun x => ∀ M ∈ M0, x ∉ M) ∪ (E \ L) ⊆ D6 F L :=
            union_subset (filter_subset _ _) hEsub
          have hc := card_le_card hsub
          rw [card_union_of_disjoint hdisj] at hc
          omega
      have htry_pm : ∀ (A B : Line), A ∈ Hp F L → B ∈ Hp F L → Disjoint A B →
          A \ L ⊆ D6 F L → B \ L ⊆ D6 F L → (A \ L).card = 2 → (B \ L).card = 2 →
          D6 F L ⊆ (A \ L) ∪ (B \ L) → EFL13Completion.Colorable F := by
        intro A B hAH hBH hAB hAs hBs hA2 hB2 hcovD
        refine colorable_of_c1_cover g hL h6 hK hu M0 hM0_out hM0_match hM0_pi {A, B} ?_
          (match_two hAB) ?_ ?_
        · intro M hM; rcases mem_insert.1 hM with hMA | hM
          · rw [hMA]; exact mem_sdiff.2 ⟨hAH, hK4_notM0 A hAs hA2⟩
          · rw [mem_singleton.1 hM]; exact mem_sdiff.2 ⟨hBH, hK4_notM0 B hBs hB2⟩
        · intro x hxD
          rcases mem_union.1 (hcovD hxD) with h | h
          · exact Or.inr ⟨A, mem_insert_self _ _, (mem_sdiff.1 h).1⟩
          · exact Or.inr ⟨B, mem_insert_of_mem (mem_singleton_self _), (mem_sdiff.1 h).1⟩
        · have := free_card_pair_lines h6 hA2 hB2; omega
      have hsub12 : N12 \ L ⊆ D6 F L := by
        rw [hN12eq, hD6_eq]; intro z hz; rcases mem_insert.1 hz with rfl | hz
        · exact mem_insert_self _ _
        · rw [mem_singleton.1 hz]; exact mem_insert_of_mem (mem_insert_self _ _)
      have hsub34 : N34 \ L ⊆ D6 F L := by
        rw [hN34eq, hD6_eq]; intro z hz; rcases mem_insert.1 hz with rfl | hz
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
        · rw [mem_singleton.1 hz]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      have hsub13 : N13 \ L ⊆ D6 F L := by
        rw [hN13eq, hD6_eq]; intro z hz; rcases mem_insert.1 hz with rfl | hz
        · exact mem_insert_self _ _
        · rw [mem_singleton.1 hz]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
      have hsub24 : N24 \ L ⊆ D6 F L := by
        rw [hN24eq, hD6_eq]; intro z hz; rcases mem_insert.1 hz with rfl | hz
        · exact mem_insert_of_mem (mem_insert_self _ _)
        · rw [mem_singleton.1 hz]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      have hsub14 : N14 \ L ⊆ D6 F L := by
        rw [hN14eq, hD6_eq]; intro z hz; rcases mem_insert.1 hz with rfl | hz
        · exact mem_insert_self _ _
        · rw [mem_singleton.1 hz]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      have hsub23 : N23 \ L ⊆ D6 F L := by
        rw [hN23eq, hD6_eq]; intro z hz; rcases mem_insert.1 hz with rfl | hz
        · exact mem_insert_of_mem (mem_insert_self _ _)
        · rw [mem_singleton.1 hz]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
      by_cases h1 : Disjoint N12 N34
      · exact htry_pm N12 N34 hN12H hN34H h1 hsub12 hsub34
          (by rw [hN12eq, card_pair hv12]) (by rw [hN34eq, card_pair hv34])
          (by rw [hN12eq, hN34eq, hD6_eq]; intro z hz; simp only [mem_union, mem_insert, mem_singleton] at hz ⊢
              rcases hz with rfl | rfl | rfl | rfl <;> simp)
      by_cases h2 : Disjoint N13 N24
      · exact htry_pm N13 N24 hN13H hN24H h2 hsub13 hsub24
          (by rw [hN13eq, card_pair hv13]) (by rw [hN24eq, card_pair hv24])
          (by rw [hN13eq, hN24eq, hD6_eq]; intro z hz; simp only [mem_union, mem_insert, mem_singleton] at hz ⊢
              rcases hz with rfl | rfl | rfl | rfl <;> simp)
      by_cases h3 : Disjoint N14 N23
      · exact htry_pm N14 N23 hN14H hN23H h3 hsub14 hsub23
          (by rw [hN14eq, card_pair hv14]) (by rw [hN23eq, card_pair hv23])
          (by rw [hN14eq, hN23eq, hD6_eq]; intro z hz; simp only [mem_union, mem_insert, mem_singleton] at hz ⊢
              rcases hz with rfl | rfl | rfl | rfl <;> simp)
      have get_shared : ∀ {A B : Line}, A ∈ Hp F L → A ≠ L → B ∈ Hp F L → B ≠ L →
          Disjoint (A \ L) (B \ L) → ¬ Disjoint A B →
          ∃ a ∈ L, a ∈ A ∧ a ∈ B ∧ A ∈ Anc F L ∧ B ∈ Anc F L := by
        intro A B hAH hAL hBH hBL hsd hnd
        obtain ⟨a, haA, haB⟩ := not_disjoint_iff.1 hnd
        have haL : a ∈ L := by
          by_contra h; exact disjoint_left.1 hsd (mem_sdiff.2 ⟨haA, h⟩) (mem_sdiff.2 ⟨haB, h⟩)
        have hAA : A ∈ Anc F L := by
          rcases hp_cases hAH with rfl | hA | hAO
          · exact (hAL rfl).elim
          · exact hA
          · exact (disjoint_left.1 (mem_filter.1 hAO).2 haA haL).elim
        have hBA : B ∈ Anc F L := by
          rcases hp_cases hBH with rfl | hB | hBO
          · exact (hBL rfl).elim
          · exact hB
          · exact (disjoint_left.1 (mem_filter.1 hBO).2 haB haL).elim
        exact ⟨a, haL, haA, haB, hAA, hBA⟩
      obtain ⟨a1, ha1L, ha1_12, ha1_34, hN12A, hN34A⟩ := get_shared hN12H hN12L hN34H hN34L
        (by rw [hN12eq, hN34eq]; exact disj_pair hv13 hv14 hv23 hv24) h1
      obtain ⟨a2, ha2L, ha2_13, ha2_24, hN13A, hN24A⟩ := get_shared hN13H hN13L hN24H hN24L
        (by rw [hN13eq, hN24eq]; exact disj_pair hv12 hv14 hv23.symm hv34) h2
      obtain ⟨a3, ha3L, ha3_14, ha3_23, hN14A, hN23A⟩ := get_shared hN14H hN14L hN23H hN23L
        (by rw [hN14eq, hN23eq]; exact disj_pair hv12 hv13 hv24.symm hv34.symm) h3
      have hne_12_13 : N12 ≠ N13 := fun e => by
        have hv2 : v2 ∈ N13 \ L := mem_sdiff.2 ⟨e ▸ (mem_sdiff.1 (hN12eq ▸ mem_insert_of_mem (mem_singleton_self _))).1, hv2L⟩
        rw [hN13eq] at hv2; simp only [mem_insert, mem_singleton] at hv2
        rcases hv2 with h | h; exact hv12 h.symm; exact hv23 h
      have hne_12_14 : N12 ≠ N14 := fun e => by
        have hv2 : v2 ∈ N14 \ L := mem_sdiff.2 ⟨e ▸ (mem_sdiff.1 (hN12eq ▸ mem_insert_of_mem (mem_singleton_self _))).1, hv2L⟩
        rw [hN14eq] at hv2; simp only [mem_insert, mem_singleton] at hv2
        rcases hv2 with h | h; exact hv12 h.symm; exact hv24 h
      have hne_13_14 : N13 ≠ N14 := fun e => by
        have hv3 : v3 ∈ N14 \ L := mem_sdiff.2 ⟨e ▸ (mem_sdiff.1 (hN13eq ▸ mem_insert_of_mem (mem_singleton_self _))).1, hv3L⟩
        rw [hN14eq] at hv3; simp only [mem_insert, mem_singleton] at hv3
        rcases hv3 with h | h; exact hv13 h.symm; exact hv34 h
      have ha12 : a1 ≠ a2 := anc_ne_of_meet_outside g hN12A hN13A
        (not_disjoint_iff.2 ⟨v1, hN12eq ▸ mem_insert_self _ _, hN13eq ▸ mem_insert_self _ _⟩)
        hne_12_13 (mem_inter.2 ⟨ha1_12, ha1L⟩) (mem_inter.2 ⟨ha2_13, ha2L⟩)
      have ha13 : a1 ≠ a3 := anc_ne_of_meet_outside g hN12A hN14A
        (not_disjoint_iff.2 ⟨v1, hN12eq ▸ mem_insert_self _ _, hN14eq ▸ mem_insert_self _ _⟩)
        hne_12_14 (mem_inter.2 ⟨ha1_12, ha1L⟩) (mem_inter.2 ⟨ha3_14, ha3L⟩)
      have ha23 : a2 ≠ a3 := anc_ne_of_meet_outside g hN13A hN14A
        (not_disjoint_iff.2 ⟨v1, hN13eq ▸ mem_insert_self _ _, hN14eq ▸ mem_insert_self _ _⟩)
        hne_13_14 (mem_inter.2 ⟨ha2_13, ha2L⟩) (mem_inter.2 ⟨ha3_14, ha3L⟩)
      refine d6_eq4_colorable_of_all_pm_shared g hL h6 hK hu hu5 hd4 ha1L ha2L ha3L ha12 ha13 ha23 ?_
      intro a ha v hvD
      simp only [mem_insert, mem_singleton] at ha
      rw [hD6_eq] at hvD; simp only [mem_insert, mem_singleton] at hvD
      rcases ha with rfl | rfl | rfl <;> rcases hvD with rfl | rfl | rfl | rfl
      · exact ⟨N12, hN12A, ha1_12, (mem_sdiff.1 (hN12eq ▸ mem_insert_self _ _)).1, hsub12⟩
      · exact ⟨N12, hN12A, ha1_12, (mem_sdiff.1 (hN12eq ▸ mem_insert_of_mem (mem_singleton_self _))).1, hsub12⟩
      · exact ⟨N34, hN34A, ha1_34, (mem_sdiff.1 (hN34eq ▸ mem_insert_self _ _)).1, hsub34⟩
      · exact ⟨N34, hN34A, ha1_34, (mem_sdiff.1 (hN34eq ▸ mem_insert_of_mem (mem_singleton_self _))).1, hsub34⟩
      · exact ⟨N13, hN13A, ha2_13, (mem_sdiff.1 (hN13eq ▸ mem_insert_self _ _)).1, hsub13⟩
      · exact ⟨N24, hN24A, ha2_24, (mem_sdiff.1 (hN24eq ▸ mem_insert_self _ _)).1, hsub24⟩
      · exact ⟨N13, hN13A, ha2_13, (mem_sdiff.1 (hN13eq ▸ mem_insert_of_mem (mem_singleton_self _))).1, hsub13⟩
      · exact ⟨N24, hN24A, ha2_24, (mem_sdiff.1 (hN24eq ▸ mem_insert_of_mem (mem_singleton_self _))).1, hsub24⟩
      · exact ⟨N14, hN14A, ha3_14, (mem_sdiff.1 (hN14eq ▸ mem_insert_self _ _)).1, hsub14⟩
      · exact ⟨N23, hN23A, ha3_23, (mem_sdiff.1 (hN23eq ▸ mem_insert_self _ _)).1, hsub23⟩
      · exact ⟨N23, hN23A, ha3_23, (mem_sdiff.1 (hN23eq ▸ mem_insert_of_mem (mem_singleton_self _))).1, hsub23⟩
      · exact ⟨N14, hN14A, ha3_14, (mem_sdiff.1 (hN14eq ▸ mem_insert_of_mem (mem_singleton_self _))).1, hsub14⟩

end D6Four


end EFL13C1Census
