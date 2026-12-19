module
public import EFL13.R6.C1Heavy
@[expose] public section

/-!
# Meetkundige D6-classificatie en budget-1-brug voor rang 6, c1

Antigravity — Gemini 4 Neon (Extra High), 7 december 2026. Privé.

Zonder enumeratie over de 23 buitenruimten bewijzen we rechtstreeks vanuit `LL.Space F` met
`L ∈ F` en `L.card = 6`:

1. `colorable_of_c1_cover`: de algemene budget-1-brug naar `LL.rule6h` (samen met
   `heavy_of_budget_one` uit `C1Heavy.lean`): elke combinatie `(M0, Cg)` die `Pi` en `D6`
   dekt met minstens `u F L` vrije punten buiten `Cg` levert `EFL13Completion.Colorable F`.
2. Pure meetkundige karakterisering van `D6 F L` (buitenpunten van totale graad 6 in `H_X`):
   * `d6_all_pairs`, `d6_unique_line_card2`, `d6_card_ne_five_six`;
   * `d6_card_three_is_quad`: `|D6| = 3` impliceert een unieke 4-lijn op `(univ \ L) \ D6`;
   * `d6_card_four_is_triple`: `|D6| = 4` impliceert een unieke 3-lijn op `(univ \ L) \ D6`.
3. Vraagbegrenzingen zonder `u = 0`:
   * `pi_card_le_six`: altijd `(Pi F L).card ≤ 6`;
   * `pi_card_le_four_of_d6_le3`: bij `(D6 F L).card ≤ 3` geldt altijd `(Pi F L).card ≤ 4`.
-/

namespace EFL13C1Census
open Finset LL EFL13C9Census EFL13K0Census

section BridgeAndD6
variable {F : Finset Line} {L : Line}

/-- De buitenpunten van volledige graad 6 in `H_X` (`deg_Anc + o = 6`). -/
def D6 (F : Finset Line) (L : Line) : Finset P :=
  (univ \ L).filter (fun x => (thru (Anc F L) x).card + o F L x = 6)

/-- Het aantal ongebruikte ankers in `LL` is gelijk aan census `u F L`. -/
theorem unused_card_eq_u (h6 : L.card = 6) : (Unused F L).card = u F L := by
  have hdisj : Disjoint (L.filter (fun a => 0 < r F L a)) (Unused F L) := by
    rw [disjoint_left]; intro a h1 h2; simp only [Unused, mem_filter] at h1 h2; omega
  have hunion : L.filter (fun a => 0 < r F L a) ∪ Unused F L = L := by
    ext a; simp only [Unused, mem_union, mem_filter]; constructor
    · rintro (h | h) <;> exact h.1
    · intro ha; by_cases h : 0 < r F L a
      · exact Or.inl ⟨ha, h⟩
      · exact Or.inr ⟨ha, by omega⟩
  have hcard := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisj, h6] at hcard
  unfold u; omega

/-- **Budget-1-brug naar `LL.rule6h` voor `c1` (`K = 0, u ≥ 1`).** -/
theorem colorable_of_c1_cover (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hK : K F L = 0) (hu : 0 < u F L)
    (M0 : Finset Line) (hM0_out : M0 ⊆ Out F L) (hM0_match : IsMatch M0)
    (hM0_pi : ∀ x ∈ Pi F L, ∃ M ∈ M0, x ∈ M)
    (Cg : Finset Line) (hCg_sub : Cg ⊆ Hp F L \ insert L M0) (hCg_match : IsMatch Cg)
    (hD6_cov : ∀ x ∈ D6 F L, (∃ M ∈ M0, x ∈ M) ∨ (∃ N ∈ Cg, x ∈ N))
    (hfree : u F L ≤ ((univ \ L).filter (fun x => ∀ N ∈ Cg, x ∉ N)).card) :
    EFL13Completion.Colorable F := by
  classical
  have hseven : (univ \ L).card = 7 := card_outside_seven h6
  set Pfree := (univ \ L).filter (fun x => ∀ N ∈ Cg, x ∉ N)
  obtain ⟨Ppm, hPpm_sub, hPpm_card⟩ := exists_subset_card_eq hfree
  have hcard_eq : Fintype.card ↥(Unused F L) = Fintype.card ↥Ppm := by
    rw [Fintype.card_coe, Fintype.card_coe, unused_card_eq_u h6, hPpm_card]
  let e : ↥(Unused F L) ≃ ↥Ppm := Fintype.equivOfCardEq hcard_eq
  let pm : P → P := fun a => if h : a ∈ Unused F L then (e ⟨a, h⟩).val else a
  have hpm_mem : ∀ a ∈ Unused F L, pm a ∈ Pfree := by
    intro a ha
    have : pm a = (e ⟨a, ha⟩).val := dite_eq_left ha
    rw [this]; exact hPpm_sub (e ⟨a, ha⟩).property
  have hpmX : ∀ a ∈ Unused F L, pm a ∉ L := fun a ha =>
    (mem_sdiff.1 (mem_filter.1 (hpm_mem a ha)).1).2
  have hpminj : ∀ a ∈ Unused F L, ∀ b ∈ Unused F L, pm a = pm b → a = b := by
    intro a ha b hb heq
    have ha' : pm a = (e ⟨a, ha⟩).val := dite_eq_left ha
    have hb' : pm b = (e ⟨b, hb⟩).val := dite_eq_left hb
    have hval : (e ⟨a, ha⟩).val = (e ⟨b, hb⟩).val := ha'.symm.trans (heq.trans hb')
    have hsub : (⟨a, ha⟩ : ↥(Unused F L)) = ⟨b, hb⟩ := e.injective (Subtype.ext hval)
    exact congrArg Subtype.val hsub
  let fixed : Finset Line := insert L (M0 ∪ Cg)
  let f : Line → Fin 13 := fun M => if M ∈ insert L M0 then 0 else 1
  have hLfix : L ∈ fixed := mem_insert_self L (M0 ∪ Cg)
  have hfL : f L = 0 := by simp [f]
  have hf01 : ∀ M ∈ fixed, f M = 0 ∨ f M = 1 := by
    intro M _
    dsimp [f]; split_ifs <;> simp
  have hCg_not0 : ∀ N ∈ Cg, N ∉ insert L M0 := fun N hN => (mem_sdiff.1 (hCg_sub hN)).2
  have hCg_Hp : ∀ N ∈ Cg, N ∈ Hp F L := fun N hN => (mem_sdiff.1 (hCg_sub hN)).1
  have hM0_Hp : ∀ M ∈ M0, M ∈ Hp F L := by
    intro M hM
    obtain ⟨hMF, hMdisj⟩ := mem_filter.1 (hM0_out hM)
    exact mem_filter.2 ⟨hMF, Or.inr (by rw [sdiff_eq_self_of_disjoint hMdisj]; exact g.size M hMF)⟩
  have hLHp : L ∈ Hp F L := mem_filter.2 ⟨hL, Or.inl rfl⟩
  have hfprop : ∀ M ∈ fixed, ∀ N ∈ fixed, Conf M N → f M ≠ f N := by
    intro M hM N hN hconf
    by_cases hM0 : M ∈ insert L M0 <;> by_cases hN0 : N ∈ insert L M0
    · exfalso
      rcases mem_insert.1 hM0 with rfl | hM' <;> rcases mem_insert.1 hN0 with rfl | hN'
      · exact hconf.1 rfl
      · exact hconf.2 (mem_filter.1 (hM0_out hN')).2.symm
      · exact hconf.2 (mem_filter.1 (hM0_out hM')).2
      · exact hconf.2 (hM0_match M hM' N hN' hconf.1)
    · simp only [f, ite_eq_left hM0, ite_eq_right hN0]; decide
    · simp only [f, ite_eq_right hM0, ite_eq_left hN0]; decide
    · exfalso
      have hMC : M ∈ Cg := by
        rcases mem_insert.1 hM with rfl | hM'
        · exact (hM0 (mem_insert_self _ _)).elim
        · rcases mem_union.1 hM' with h | h
          · exact (hM0 (mem_insert_of_mem h)).elim
          · exact h
      have hNC : N ∈ Cg := by
        rcases mem_insert.1 hN with rfl | hN'
        · exact (hN0 (mem_insert_self _ _)).elim
        · rcases mem_union.1 hN' with h | h
          · exact (hN0 (mem_insert_of_mem h)).elim
          · exact h
      exact hconf.2 (hCg_match M hMC N hNC hconf.1)
  have hG1 : ∀ a ∈ Unused F L, ∀ M ∈ fixed, pm a ∈ M → f M ≠ 1 := by
    intro a ha M hM hpmM
    by_cases hM0 : M ∈ insert L M0
    · simp only [f, ite_eq_left hM0]; decide
    · exfalso
      have hMC : M ∈ Cg := by
        rcases mem_insert.1 hM with rfl | hM'
        · exact (hM0 (mem_insert_self _ _)).elim
        · rcases mem_union.1 hM' with h | h
          · exact (hM0 (mem_insert_of_mem h)).elim
          · exact h
      exact (mem_filter.1 (hpm_mem a ha)).2 M hMC hpmM
  have hG2 : ∀ a ∈ Unused F L, (thru (Anc F L) (pm a)).card + o F L (pm a) = 6 →
      (0 : Fin 13) ∈ colsF F L fixed f (pm a) := by
    intro a ha hdeg6
    have hD6a : pm a ∈ D6 F L := mem_filter.2 ⟨(mem_filter.1 (hpm_mem a ha)).1, hdeg6⟩
    rcases hD6_cov (pm a) hD6a with ⟨M, hM0, hpmM⟩ | ⟨N, hNC, hpmN⟩
    · exact mem_image.2 ⟨M, mem_filter.2 ⟨mem_thru.2 ⟨hM0_Hp M hM0, hpmM⟩,
        mem_insert_of_mem (mem_union_left _ hM0)⟩, by simp [f, hM0]⟩
    · exact ((mem_filter.1 (hpm_mem a ha)).2 N hNC hpmN).elim
  have hG3 : (Unused F L).Nonempty → ∀ x ∉ L, (thru (Anc F L) x).card + o F L x = 6 →
      (0 : Fin 13) ∈ colsF F L fixed f x ∨ (1 : Fin 13) ∈ colsF F L fixed f x := by
    intro _ x hxL hdeg6
    have hD6x : x ∈ D6 F L := mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hxL⟩, hdeg6⟩
    rcases hD6_cov x hD6x with ⟨M, hM0, hxM⟩ | ⟨N, hNC, hxN⟩
    · left
      exact mem_image.2 ⟨M, mem_filter.2 ⟨mem_thru.2 ⟨hM0_Hp M hM0, hxM⟩,
        mem_insert_of_mem (mem_union_left _ hM0)⟩, by simp [f, hM0]⟩
    · right
      exact mem_image.2 ⟨N, mem_filter.2 ⟨mem_thru.2 ⟨hCg_Hp N hNC, hxN⟩,
        mem_insert_of_mem (mem_union_right _ hNC)⟩, by dsimp [f]; exact ite_eq_right (hCg_not0 N hNC)⟩
  have hC1 : ∀ a ∈ L, 1 ≤ r F L a → ∀ x ∉ L, ({a, x} : Line) ∈ F →
      r F L a + o F L x ≤ 6 + (colsF F L fixed f a ∩ colsF F L fixed f x).card := by
    intro a haL hr1 x hxL hpair
    have hnc : ¬ covered F L a x := not_covered_of_pair g haL hxL hpair
    have hdem : (a, x) ∈ demand F L :=
      mem_filter.2 ⟨mem_product.2 ⟨haL, mem_sdiff.2 ⟨mem_univ _, hxL⟩⟩, hr1, hnc⟩
    have hneed_le : need F L a x ≤ 1 := need_le_one_of_K_eq_zero hK hdem
    by_cases hle6 : r F L a + o F L x ≤ 6
    · omega
    · have hxPi : x ∈ Pi F L :=
        mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hxL⟩, a, haL, hdem, by unfold need; omega⟩
      obtain ⟨M, hM0, hxM⟩ := hM0_pi x hxPi
      have h0a : (0 : Fin 13) ∈ colsF F L fixed f a :=
        mem_image.2 ⟨L, mem_filter.2 ⟨mem_thru.2 ⟨hLHp, haL⟩, hLfix⟩, hfL⟩
      have h0x : (0 : Fin 13) ∈ colsF F L fixed f x :=
        mem_image.2 ⟨M, mem_filter.2 ⟨mem_thru.2 ⟨hM0_Hp M hM0, hxM⟩,
          mem_insert_of_mem (mem_union_left _ hM0)⟩, by simp [f, hM0]⟩
      have h1 : 1 ≤ (colsF F L fixed f a ∩ colsF F L fixed f x).card :=
        card_pos.2 ⟨0, mem_inter.2 ⟨h0a, h0x⟩⟩
      unfold need at hneed_le
      omega
  exact rule6h g hL hseven fixed f hLfix hfL hfprop 1 (by decide) pm hpmX hpminj
    hG1 hG2 hG3 hC1 (heavy_of_budget_one g hL h6 hu hLfix hf01 pm)

/-! ## Meetkundige eigenschappen van `D6 F L` -/

/-- Door elke twee verschillende buitenpunten gaat een lijn van `Hp F L` ongelijk aan `L`. -/
theorem exists_hp_of_pair (g : Space F) {x y : P} (hx : x ∉ L) (hy : y ∉ L) (hxy : x ≠ y) :
    ∃ N ∈ Hp F L, N ≠ L ∧ x ∈ N ∧ y ∈ N := by
  obtain ⟨N, hNF, hxN, hyN⟩ := g.complete x y hxy
  have hNL : N ≠ L := fun e => hx (e ▸ hxN)
  have hsub : ({x, y} : Finset P) ⊆ N \ L := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact mem_sdiff.2 ⟨hxN, hx⟩
    · rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hyN, hy⟩
  have h2 : 2 ≤ (N \ L).card := by
    have := card_le_card hsub; rwa [card_pair hxy] at this
  exact ⟨N, mem_filter.2 ⟨hNF, Or.inr h2⟩, hNL, hxN, hyN⟩

/-- De som van `((N \ L).erase x).card` over alle lijnen van `Anc ∪ Out` door `x ∉ L` is ≤ 6. -/
theorem thru_anc_out_sum_le (g : Space F) (h6 : L.card = 6) {x : P} (hx : x ∉ L) :
    ∑ N ∈ thru (Anc F L) x ∪ thru (Out F L) x, ((N \ L).erase x).card ≤ 6 := by
  classical
  set T := thru (Anc F L) x ∪ thru (Out F L) x
  have hmem : ∀ N ∈ T, N ∈ F ∧ x ∈ N ∧ 2 ≤ (N \ L).card := by
    intro N hN
    rcases mem_union.1 hN with hA | hO
    · obtain ⟨hNA, hxN⟩ := mem_thru.1 hA
      exact ⟨(mem_filter.1 hNA).1, hxN, (mem_filter.1 hNA).2.2.2⟩
    · obtain ⟨hNO, hxN⟩ := mem_thru.1 hO
      obtain ⟨hNF, hdisj⟩ := mem_filter.1 hNO
      exact ⟨hNF, hxN, by rw [sdiff_eq_self_of_disjoint hdisj]; exact g.size N hNF⟩
  have pd : (T : Set Line).PairwiseDisjoint (fun N => (N \ L).erase x) := by
    intro M hM N hN ne
    rw [Function.onFun, disjoint_left]
    intro y yM yN
    exact ne (g.eq (hmem M hM).1 (hmem N hN).1 (ne_of_mem_erase yM).symm (hmem M hM).2.1
      (mem_sdiff.1 (mem_of_mem_erase yM)).1 (hmem N hN).2.1 (mem_sdiff.1 (mem_of_mem_erase yN)).1)
  have sub : T.biUnion (fun N => (N \ L).erase x) ⊆ (univ \ L).erase x := by
    intro y hy
    obtain ⟨N, -, yN⟩ := mem_biUnion.1 hy
    exact mem_erase.2 ⟨ne_of_mem_erase yN,
      mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 (mem_of_mem_erase yN)).2⟩⟩
  have hb := card_le_card sub
  rw [card_biUnion pd, card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hx⟩),
    card_outside_seven h6] at hb
  exact hb

theorem thru_anc_out_disjoint {x : P} : Disjoint (thru (Anc F L) x) (thru (Out F L) x) := by
  rw [disjoint_left]
  intro N hA hO
  exact (mem_filter.1 (mem_thru.1 hA).1).2.2.1 (mem_filter.1 (mem_thru.1 hO).1).2

/-- Elke `Hp`-lijn ongelijk aan `L` door een punt van `D6 F L` heeft precies 2 buitenpunten. -/
theorem d6_all_pairs (g : Space F) (h6 : L.card = 6) {x : P} (hxD : x ∈ D6 F L)
    {N : Line} (hNH : N ∈ Hp F L) (hNL : N ≠ L) (hxN : x ∈ N) : (N \ L).card = 2 := by
  classical
  have hxL : x ∉ L := (mem_sdiff.1 (mem_filter.1 hxD).1).2
  have hdeg6 : (thru (Anc F L) x).card + o F L x = 6 := (mem_filter.1 hxD).2
  set T := thru (Anc F L) x ∪ thru (Out F L) x
  have hT6 : T.card = 6 := by
    rw [card_union_of_disjoint thru_anc_out_disjoint]; exact hdeg6
  have hNT : N ∈ T := by
    rcases hp_cases hNH with rfl | hA | hO
    · exact (hNL rfl).elim
    · exact mem_union_left _ (mem_thru.2 ⟨hA, hxN⟩)
    · exact mem_union_right _ (mem_thru.2 ⟨hO, hxN⟩)
  have hsum := thru_anc_out_sum_le g h6 hxL
  rw [← add_sum_erase _ _ hNT] at hsum
  have hrest : (T.erase N).card * 1 ≤ ∑ M ∈ T.erase N, ((M \ L).erase x).card := by
    refine card_nsmul_le_sum _ _ 1 (fun M hM => ?_)
    have hMT := mem_of_mem_erase hM
    rcases mem_union.1 hMT with hA | hO
    · have h2 := (mem_filter.1 (mem_thru.1 hA).1).2.2.2
      rw [card_erase_of_mem (mem_sdiff.2 ⟨(mem_thru.1 hA).2, hxL⟩)]; omega
    · obtain ⟨hMF, hdisj⟩ := mem_filter.1 (mem_thru.1 hO).1
      have h2 := g.size M hMF
      rw [card_erase_of_mem (mem_sdiff.2 ⟨(mem_thru.1 hO).2, hxL⟩),
        sdiff_eq_self_of_disjoint hdisj]; omega
  rw [card_erase_of_mem hNT, hT6] at hrest
  have hge2 : 2 ≤ (N \ L).card := by
    rcases (mem_filter.1 hNH).2 with rfl | h2
    · exact (hNL rfl).elim
    · exact h2
  rw [card_erase_of_mem (mem_sdiff.2 ⟨hxN, hxL⟩)] at hsum
  omega

/-- Elke buitenpunt-pair met minstens één punt in `D6` bepaalt een `Hp`-lijn met precies dat paar
als buitenprojectie. -/
theorem d6_pair_line (g : Space F) (h6 : L.card = 6) {x y : P} (hxD : x ∈ D6 F L)
    (hy : y ∉ L) (hxy : x ≠ y) : ∃ N ∈ Hp F L, N ≠ L ∧ N \ L = {x, y} := by
  have hxL : x ∉ L := (mem_sdiff.1 (mem_filter.1 hxD).1).2
  obtain ⟨N, hNH, hNL, hxN, hyN⟩ := exists_hp_of_pair g hxL hy hxy
  have h2 := d6_all_pairs g h6 hxD hNH hNL hxN
  have hsub : ({x, y} : Finset P) ⊆ N \ L := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact mem_sdiff.2 ⟨hxN, hxL⟩
    · rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hyN, hy⟩
  have heq : N \ L = {x, y} := (eq_of_subset_of_card_le hsub (by rw [h2, card_pair hxy])).symm
  exact ⟨N, hNH, hNL, heq⟩

/-- Als elke `Hp`-lijn ≠ `L` door `x ∉ L` precies 2 buitenpunten heeft, dan ligt `x` in `D6 F L`. -/
theorem mem_d6_of_all_pairs (g : Space F) (h6 : L.card = 6) {x : P} (hx : x ∉ L)
    (hall : ∀ N ∈ Hp F L, N ≠ L → x ∈ N → (N \ L).card = 2) : x ∈ D6 F L := by
  classical
  set T := thru (Anc F L) x ∪ thru (Out F L) x
  have hcard : (univ \ L).erase x ⊆ T.biUnion (fun N => (N \ L).erase x) := by
    intro y hy
    have hyx : y ≠ x := ne_of_mem_erase hy
    have hyL : y ∉ L := (mem_sdiff.1 (mem_of_mem_erase hy)).2
    obtain ⟨N, hNH, hNL, hxN, hyN⟩ := exists_hp_of_pair g hx hyL hyx.symm
    have hNT : N ∈ T := by
      rcases hp_cases hNH with rfl | hA | hO
      · exact (hNL rfl).elim
      · exact mem_union_left _ (mem_thru.2 ⟨hA, hxN⟩)
      · exact mem_union_right _ (mem_thru.2 ⟨hO, hxN⟩)
    exact mem_biUnion.2 ⟨N, hNT, mem_erase.2 ⟨hyx, mem_sdiff.2 ⟨hyN, hyL⟩⟩⟩
  have hle : 6 ≤ T.card := by
    have h1 := (card_le_card hcard).trans card_biUnion_le
    rw [card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hx⟩), card_outside_seven h6] at h1
    have h2 : ∑ N ∈ T, ((N \ L).erase x).card ≤ T.card * 1 := by
      refine sum_le_card_nsmul T _ 1 (fun N hN => ?_)
      have hN' : N ∈ Hp F L ∧ N ≠ L ∧ x ∈ N := by
        rcases mem_union.1 hN with hA | hO
        · obtain ⟨hNA, hxN⟩ := mem_thru.1 hA
          exact ⟨mem_filter.2 ⟨(mem_filter.1 hNA).1, Or.inr (mem_filter.1 hNA).2.2.2⟩,
            (mem_filter.1 hNA).2.1, hxN⟩
        · obtain ⟨hNO, hxN⟩ := mem_thru.1 hO
          obtain ⟨hNF, hdisj⟩ := mem_filter.1 hNO
          exact ⟨mem_filter.2 ⟨hNF, Or.inr (by rw [sdiff_eq_self_of_disjoint hdisj]; exact g.size N hNF)⟩,
            fun e => hx (e ▸ hxN), hxN⟩
      rw [card_erase_of_mem (mem_sdiff.2 ⟨hN'.2.2, hx⟩), hall N hN'.1 hN'.2.1 hN'.2.2]
    omega
  have hup : (thru (Anc F L) x).card + o F L x ≤ 6 := by
    have := outside_budget g hx; rw [card_outside_seven h6] at this; omega
  have hTeq : T.card = (thru (Anc F L) x).card + o F L x :=
    card_union_of_disjoint thru_anc_out_disjoint
  exact mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hx⟩, by omega⟩

/-- Een punt buiten `D6 F L` ligt op een `Hp`-lijn met minstens 3 buitenpunten, volledig binnen
`(univ \ L) \ D6 F L`. -/
theorem exists_ge3_of_not_d6 (g : Space F) (h6 : L.card = 6) {x : P}
    (hx : x ∉ L) (hxD : x ∉ D6 F L) :
    ∃ N ∈ Hp F L, N ≠ L ∧ x ∈ N ∧ 3 ≤ (N \ L).card ∧ N \ L ⊆ (univ \ L) \ D6 F L := by
  have hex : ∃ N ∈ Hp F L, N ≠ L ∧ x ∈ N ∧ (N \ L).card ≠ 2 := by
    by_contra h
    push Not at h
    exact hxD (mem_d6_of_all_pairs g h6 hx h)
  obtain ⟨N, hNH, hNL, hxN, hne2⟩ := hex
  have hge2 : 2 ≤ (N \ L).card := by
    rcases (mem_filter.1 hNH).2 with rfl | h2
    · exact (hNL rfl).elim
    · exact h2
  have h3 : 3 ≤ (N \ L).card := by omega
  refine ⟨N, hNH, hNL, hxN, h3, fun z hz => ?_⟩
  refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩, fun hzD => ?_⟩
  have h2 := d6_all_pairs g h6 hzD hNH hNL (mem_sdiff.1 hz).1
  omega

/-- Op 7 buitenpunten kan `D6 F L` nooit grootte 5 of 6 hebben. -/
theorem d6_card_ne_five_six (g : Space F) (h6 : L.card = 6) :
    (D6 F L).card ≠ 5 ∧ (D6 F L).card ≠ 6 := by
  have hsub : D6 F L ⊆ univ \ L := filter_subset _ _
  have hbad : ∀ k, (D6 F L).card = k → k = 5 ∨ k = 6 → False := by
    intro k hk h56
    have hrem : ((univ \ L) \ D6 F L).card = 7 - k := by
      rw [card_sdiff_of_subset hsub, card_outside_seven h6, hk]
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < ((univ \ L) \ D6 F L).card)
    obtain ⟨hxX, hxD⟩ := mem_sdiff.1 hx
    obtain ⟨N, -, -, -, h3, hNsub⟩ := exists_ge3_of_not_d6 g h6 (mem_sdiff.1 hxX).2 hxD
    have hc := card_le_card hNsub
    omega
  exact ⟨fun h => hbad 5 h (Or.inl rfl), fun h => hbad 6 h (Or.inr rfl)⟩

/-- Bij `|D6| = 3` vormt `(univ \ L) \ D6` een enkele 4-lijn in `Hp F L`. -/
theorem d6_card_three_is_quad (g : Space F) (h6 : L.card = 6) (h3 : (D6 F L).card = 3) :
    ∃ NQ ∈ Hp F L, NQ ≠ L ∧ NQ \ L = (univ \ L) \ D6 F L := by
  have hD6sub : D6 F L ⊆ univ \ L := filter_subset _ _
  have hQ4 : ((univ \ L) \ D6 F L).card = 4 := by
    rw [card_sdiff_of_subset hD6sub, card_outside_seven h6, h3]
  obtain ⟨x, hxQ⟩ := card_pos.1 (by omega : 0 < ((univ \ L) \ D6 F L).card)
  obtain ⟨N, hNH, hNL, -, hge3, hNsub⟩ :=
    exists_ge3_of_not_d6 g h6 (mem_sdiff.1 (mem_sdiff.1 hxQ).1).2 (mem_sdiff.1 hxQ).2
  by_cases h4 : (N \ L).card = 4
  · exact ⟨N, hNH, hNL, eq_of_subset_of_card_le hNsub (by omega)⟩
  · exfalso
    have hN3 : (N \ L).card = 3 := by have := card_le_card hNsub; omega
    have hrem1 : (((univ \ L) \ D6 F L) \ (N \ L)).card = 1 := by
      rw [card_sdiff_of_subset hNsub, hQ4, hN3]
    obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < (((univ \ L) \ D6 F L) \ (N \ L)).card)
    obtain ⟨hzQ, hzN⟩ := mem_sdiff.1 hz
    obtain ⟨N', hN'H, hN'L, hzN', hge3', hN'sub⟩ :=
      exists_ge3_of_not_d6 g h6 (mem_sdiff.1 (mem_sdiff.1 hzQ).1).2 (mem_sdiff.1 hzQ).2
    have hne : N ≠ N' := fun e => hzN (mem_sdiff.2 ⟨e ▸ hzN', (mem_sdiff.1 (mem_sdiff.1 hzQ).1).2⟩)
    have hinter : 2 ≤ ((N \ L) ∩ (N' \ L)).card := by
      have hu := card_union_add_card_inter (N \ L) (N' \ L)
      have hle4 : ((N \ L) ∪ (N' \ L)).card ≤ 4 :=
        (card_le_card (union_subset hNsub hN'sub)).trans (by omega)
      omega
    have hlin := g.linear N (mem_filter.1 hNH).1 N' (mem_filter.1 hN'H).1 hne
    have hsub_i : (N \ L) ∩ (N' \ L) ⊆ N ∩ N' := fun w hw =>
      mem_inter.2 ⟨(mem_sdiff.1 (mem_inter.1 hw).1).1, (mem_sdiff.1 (mem_inter.1 hw).2).1⟩
    have := card_le_card hsub_i
    omega

/-- Bij `|D6| = 4` vormt `(univ \ L) \ D6` een enkele 3-lijn in `Hp F L`. -/
theorem d6_card_four_is_triple (g : Space F) (h6 : L.card = 6) (h4 : (D6 F L).card = 4) :
    ∃ NT ∈ Hp F L, NT ≠ L ∧ NT \ L = (univ \ L) \ D6 F L := by
  have hD6sub : D6 F L ⊆ univ \ L := filter_subset _ _
  have hT3 : ((univ \ L) \ D6 F L).card = 3 := by
    rw [card_sdiff_of_subset hD6sub, card_outside_seven h6, h4]
  obtain ⟨x, hxT⟩ := card_pos.1 (by omega : 0 < ((univ \ L) \ D6 F L).card)
  obtain ⟨N, hNH, hNL, -, hge3, hNsub⟩ :=
    exists_ge3_of_not_d6 g h6 (mem_sdiff.1 (mem_sdiff.1 hxT).1).2 (mem_sdiff.1 hxT).2
  exact ⟨N, hNH, hNL, eq_of_subset_of_card_le hNsub (by omega)⟩

/-! ## Universele begrenzingen op `Pi F L` -/

/-- Voor elke lineaire ruimte met `L.card = 6` geldt `(Pi F L).card ≤ 6` (`|Pi| = 7` is onmogelijk). -/
theorem pi_card_le_six (g : Space F) (hL : L ∈ F) (h6 : L.card = 6) :
    (Pi F L).card ≤ 6 := by
  classical
  have hPi_sub : Pi F L ⊆ univ \ L := filter_subset _ _
  have hle7 : (Pi F L).card ≤ 7 := (card_le_card hPi_sub).trans (by rw [card_outside_seven h6])
  by_contra hlt
  have h7 : (Pi F L).card = 7 := by omega
  have hPi_eq : Pi F L = univ \ L := eq_of_subset_of_card_le hPi_sub (by rw [card_outside_seven h6, h7])
  have ho5 : ∀ x ∈ univ \ L, 5 ≤ o F L x := fun x hx =>
    pi_o_ge_five_of_ge_five g hL h6 (by omega) x (hPi_eq ▸ hx)
  have hanc1 : ∀ x ∈ univ \ L, (thru (Anc F L) x).card ≤ 1 := by
    intro x hx
    have hb := outside_budget g (mem_sdiff.1 hx).2
    rw [card_outside_seven h6] at hb
    have := ho5 x hx
    omega
  -- Dubbele telling op Anc: 2 * |Anc| ≤ ∑ x ∈ univ \ L, (thru Anc x).card ≤ 7 ⟹ |Anc| ≤ 3.
  have hAnc3 : (Anc F L).card ≤ 3 := by
    have hdc : ∑ N ∈ Anc F L, (N \ L).card = ∑ x ∈ univ \ L, (thru (Anc F L) x).card := by
      have h1 : ∀ N ∈ Anc F L, (N \ L).card = ∑ x ∈ univ \ L, if x ∈ N then 1 else 0 := by
        intro N _
        rw [← card_filter]
        congr 1; ext x; simp [and_comm]
      have h2 : ∀ x ∈ univ \ L, (thru (Anc F L) x).card = ∑ N ∈ Anc F L, if x ∈ N then 1 else 0 := by
        intro x _; rw [thru, card_filter]
      rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
    have hlow : (Anc F L).card * 2 ≤ ∑ N ∈ Anc F L, (N \ L).card :=
      card_nsmul_le_sum (Anc F L) (fun N => (N \ L).card) 2
        (fun N hN => (mem_filter.1 hN).2.2.2)
    have hup : ∑ x ∈ univ \ L, (thru (Anc F L) x).card ≤ 7 := by
      have h := sum_le_card_nsmul (univ \ L) (fun x => (thru (Anc F L) x).card) 1 hanc1
      rw [card_outside_seven h6] at h
      simpa using h
    omega
  by_cases hex2 : ∃ a0 ∈ L, 2 ≤ r F L a0
  · obtain ⟨a0, ha0L, hr2⟩ := hex2
    have hother : ∀ a ∈ L, a ≠ a0 → r F L a ≤ 1 := by
      intro a haL ha0
      have hsum := anc_card_eq_sum_r g hL
      have hsub : ({a0, a} : Finset P) ⊆ L := by
        intro z hz; rcases mem_insert.1 hz with rfl | hz
        · exact ha0L
        · rw [mem_singleton.1 hz]; exact haL
      have hle := sum_le_sum_of_subset (f := r F L) hsub
      rw [sum_pair ha0.symm] at hle
      omega
    obtain ⟨N0, hN0⟩ := card_pos.1 (by unfold r at hr2; omega : 0 < (thru (Anc F L) a0).card)
    have hN0A := (mem_thru.1 hN0).1
    have hN0ge : 2 ≤ (N0 \ L).card := (mem_filter.1 hN0A).2.2.2
    obtain ⟨y, hyN0⟩ := card_pos.1 (by omega : 0 < (N0 \ L).card)
    have hyL : y ∉ L := (mem_sdiff.1 hyN0).2
    have hyPi : y ∈ Pi F L := hPi_eq ▸ mem_sdiff.2 ⟨mem_univ _, hyL⟩
    have hycov : covered F L a0 y := ⟨N0, hN0A, (mem_thru.1 hN0).2, (mem_sdiff.1 hyN0).1⟩
    have hyo5 : o F L y ≤ 5 := by
      have hpos : 1 ≤ (thru (Anc F L) y).card :=
        card_pos.2 ⟨N0, mem_thru.2 ⟨hN0A, (mem_sdiff.1 hyN0).1⟩⟩
      have hb := outside_budget g hyL
      rw [card_outside_seven h6] at hb
      omega
    obtain ⟨-, a, haL, hdem, hneed⟩ := mem_filter.1 hyPi
    have hnc := (mem_filter.1 hdem).2.2
    have ha0 : a ≠ a0 := fun e => hnc (e ▸ hycov)
    have hra1 := hother a haL ha0
    unfold need at hneed
    omega
  · push Not at hex2
    -- Alle ankers hebben r ≤ 1, dus elk x ∈ univ \ L heeft o(x) = 6, dus Anc = ∅, dus Pi = ∅!
    obtain ⟨x, hxX⟩ := card_pos.1 (by rw [card_outside_seven h6]; omega : 0 < (univ \ L).card)
    have hxPi : x ∈ Pi F L := hPi_eq ▸ hxX
    obtain ⟨-, a, haL, hdem, hneed⟩ := mem_filter.1 hxPi
    have hra0 : 0 < r F L a := (mem_filter.1 hdem).2.1
    obtain ⟨N, hN⟩ := card_pos.1 (by unfold r at hra0; omega : 0 < (thru (Anc F L) a).card)
    have hNA := (mem_thru.1 hN).1
    obtain ⟨y, hyN⟩ := card_pos.1 (by have := (mem_filter.1 hNA).2.2.2; omega : 0 < (N \ L).card)
    have hyL : y ∉ L := (mem_sdiff.1 hyN).2
    have hyPi : y ∈ Pi F L := hPi_eq ▸ mem_sdiff.2 ⟨mem_univ _, hyL⟩
    obtain ⟨-, b, hbL, -, hneedb⟩ := mem_filter.1 hyPi
    have hrb1 : r F L b ≤ 1 := by have := hex2 b hbL; omega
    have hypos : 1 ≤ (thru (Anc F L) y).card :=
      card_pos.2 ⟨N, mem_thru.2 ⟨hNA, (mem_sdiff.1 hyN).1⟩⟩
    have hb := outside_budget g hyL
    rw [card_outside_seven h6] at hb
    unfold need at hneedb
    omega

/-- Bij `(D6 F L).card ≤ 3` geldt altijd `(Pi F L).card ≤ 4` (ook voor `u ≥ 1`). -/
theorem pi_card_le_four_of_d6_le3 (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hd : (D6 F L).card ≤ 3) : (Pi F L).card ≤ 4 := by
  classical
  by_contra h5'
  have h5 : 5 ≤ (Pi F L).card := by omega
  have hseven := card_outside_seven h6
  have ho5 : ∀ x ∈ Pi F L, 5 ≤ o F L x := pi_o_ge_five_of_ge_five g hL h6 h5
  by_cases hd3 : (D6 F L).card = 3
  · obtain ⟨NQ, hNQH, hNQL, hNQeq⟩ := d6_card_three_is_quad g h6 hd3
    -- Elk punt van Q = (univ \ L) \ D6 heeft buiten+anker-graad ≤ 4 (want NQ gebruikt 3 andere punten).
    have hPi_sub_D6 : Pi F L ⊆ D6 F L := by
      intro x hxPi
      have hxX : x ∈ univ \ L := (mem_filter.1 hxPi).1
      have hxL : x ∉ L := (mem_sdiff.1 hxX).2
      by_contra hxD
      have hxQ : x ∈ NQ \ L := by rw [hNQeq]; exact mem_sdiff.2 ⟨hxX, hxD⟩
      set T := thru (Anc F L) x ∪ thru (Out F L) x
      have hNQT : NQ ∈ T := by
        rcases hp_cases hNQH with rfl | hA | hO
        · exact (hNQL rfl).elim
        · exact mem_union_left _ (mem_thru.2 ⟨hA, (mem_sdiff.1 hxQ).1⟩)
        · exact mem_union_right _ (mem_thru.2 ⟨hO, (mem_sdiff.1 hxQ).1⟩)
      have hsum := thru_anc_out_sum_le g h6 hxL
      rw [← add_sum_erase _ _ hNQT] at hsum
      have hNQ3 : ((NQ \ L).erase x).card = 3 := by
        have hD6sub : D6 F L ⊆ univ \ L := filter_subset _ _
        rw [card_erase_of_mem hxQ, hNQeq, card_sdiff_of_subset hD6sub, hseven, hd3]
      have hrest : (T.erase NQ).card * 1 ≤ ∑ M ∈ T.erase NQ, ((M \ L).erase x).card := by
        refine card_nsmul_le_sum _ _ 1 (fun M hM => ?_)
        rcases mem_union.1 (mem_of_mem_erase hM) with hA | hO
        · have h2 := (mem_filter.1 (mem_thru.1 hA).1).2.2.2
          rw [card_erase_of_mem (mem_sdiff.2 ⟨(mem_thru.1 hA).2, hxL⟩)]; omega
        · obtain ⟨hMF, hdisj⟩ := mem_filter.1 (mem_thru.1 hO).1
          rw [card_erase_of_mem (mem_sdiff.2 ⟨(mem_thru.1 hO).2, hxL⟩),
            sdiff_eq_self_of_disjoint hdisj]
          have := g.size M hMF; omega
      have hTeq : T.card = (thru (Anc F L) x).card + o F L x :=
        card_union_of_disjoint thru_anc_out_disjoint
      rw [card_erase_of_mem hNQT] at hrest
      have hge5 := ho5 x hxPi
      omega
    have := card_le_card hPi_sub_D6
    omega
  · -- Geval |D6| ≤ 2: elk punt van S0 = Pi \ D6 heeft o = 5 en anc_deg = 0!
    set S0 := Pi F L \ D6 F L
    have hS0_ge : 5 - (D6 F L).card ≤ S0.card := by
      have hcov : Pi F L ⊆ S0 ∪ D6 F L := fun x hx =>
        if h : x ∈ D6 F L then mem_union_right _ h else mem_union_left _ (mem_sdiff.2 ⟨hx, h⟩)
      have := (card_le_card hcov).trans (card_union_le _ _)
      omega
    have hS0_anc0 : ∀ x ∈ S0, o F L x = 5 ∧ (thru (Anc F L) x).card = 0 := by
      intro x hx
      obtain ⟨hxPi, hxD⟩ := mem_sdiff.1 hx
      have hxX : x ∈ univ \ L := (mem_filter.1 hxPi).1
      have hxL : x ∉ L := (mem_sdiff.1 hxX).2
      have hb := outside_budget g hxL; rw [hseven] at hb
      have hne6 : (thru (Anc F L) x).card + o F L x ≠ 6 := fun h =>
        hxD (mem_filter.2 ⟨hxX, h⟩)
      have hge5 := ho5 x hxPi
      omega
    set Y := (univ \ L) \ S0
    have hS0_sub : S0 ⊆ univ \ L := fun x hx => (mem_filter.1 (mem_sdiff.1 hx).1).1
    have hY_le : Y.card ≤ 2 + (D6 F L).card := by
      rw [card_sdiff_of_subset hS0_sub, hseven]; omega
    have hAnc_in_Y : ∀ N ∈ Anc F L, N \ L ⊆ Y := by
      intro N hNA z hz
      refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩, fun hzS0 => ?_⟩
      have h0 := (hS0_anc0 z hzS0).2
      have hpos : 0 < (thru (Anc F L) z).card :=
        card_pos.2 ⟨N, mem_thru.2 ⟨hNA, (mem_sdiff.1 hz).1⟩⟩
      omega
    -- Voor elk anker a geldt 2 * r(a) ≤ Y.card (en bij gelijkheid dekt a heel Y).
    have hr_bound : ∀ a ∈ L, 2 * r F L a ≤ Y.card := by
      intro a haL
      set Ta := thru (Anc F L) a
      have hpd : (Ta : Set Line).PairwiseDisjoint (fun N => N \ L) := by
        intro M hM N hN ne
        rw [Function.onFun, disjoint_left]
        intro z hzM hzN
        have haz : a ≠ z := fun e => (mem_sdiff.1 hzM).2 (e ▸ haL)
        exact ne (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1 haz
          (mem_thru.1 hM).2 (mem_sdiff.1 hzM).1 (mem_thru.1 hN).2 (mem_sdiff.1 hzN).1)
      have hbi : Ta.biUnion (fun N => N \ L) ⊆ Y := by
        intro z hz
        obtain ⟨N, hNT, hzN⟩ := mem_biUnion.1 hz
        exact hAnc_in_Y N (mem_thru.1 hNT).1 hzN
      have hlow : Ta.card * 2 ≤ ∑ N ∈ Ta, (N \ L).card :=
        card_nsmul_le_sum Ta (fun N => (N \ L).card) 2
          (fun N hN => (mem_filter.1 (mem_thru.1 hN).1).2.2.2)
      have hup := card_le_card hbi
      rw [card_biUnion hpd] at hup
      have hTeq : Ta.card = r F L a := rfl
      omega
    have hS0_pos : 0 < S0.card := by omega
    obtain ⟨x0, hx0S0⟩ := card_pos.1 hS0_pos
    obtain ⟨-, a0, ha0L, -, hneed0⟩ := mem_filter.1 (mem_sdiff.1 hx0S0).1
    have ho0 := (hS0_anc0 x0 hx0S0).1
    have hr0 : 2 ≤ r F L a0 := by unfold need at hneed0; omega
    have hY4 : Y.card = 4 := by have := hr_bound a0 ha0L; omega
    -- Elk anker a met r(a) = 2 dekt heel Y!
    have hr2_cov_Y : ∀ a ∈ L, r F L a = 2 → ∀ y ∈ Y, covered F L a y := by
      intro a haL hra2 y hyY
      set Ta := thru (Anc F L) a
      have hpd : (Ta : Set Line).PairwiseDisjoint (fun N => N \ L) := by
        intro M hM N hN ne
        rw [Function.onFun, disjoint_left]
        intro z hzM hzN
        have haz : a ≠ z := fun e => (mem_sdiff.1 hzM).2 (e ▸ haL)
        exact ne (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1 haz
          (mem_thru.1 hM).2 (mem_sdiff.1 hzM).1 (mem_thru.1 hN).2 (mem_sdiff.1 hzN).1)
      have hbi : Ta.biUnion (fun N => N \ L) ⊆ Y := by
        intro z hz
        obtain ⟨N, hNT, hzN⟩ := mem_biUnion.1 hz
        exact hAnc_in_Y N (mem_thru.1 hNT).1 hzN
      have hlow : Ta.card * 2 ≤ ∑ N ∈ Ta, (N \ L).card :=
        card_nsmul_le_sum Ta (fun N => (N \ L).card) 2
          (fun N hN => (mem_filter.1 (mem_thru.1 hN).1).2.2.2)
      have heq : Ta.biUnion (fun N => N \ L) = Y := by
        apply eq_of_subset_of_card_le hbi
        rw [card_biUnion hpd]
        have hTeq : Ta.card = 2 := hra2
        omega
      have hy_in : y ∈ Ta.biUnion (fun N => N \ L) := by rw [heq]; exact hyY
      obtain ⟨N, hNT, hyN⟩ := mem_biUnion.1 hy_in
      exact ⟨N, (mem_thru.1 hNT).1, (mem_thru.1 hNT).2, (mem_sdiff.1 hyN).1⟩
    -- Dan kan geen enkel punt van D6 in Pi liggen!
    have hD6_not_Pi : ∀ v ∈ D6 F L, v ∉ Pi F L := by
      intro v hvD hvPi
      have hvY : v ∈ Y := mem_sdiff.2 ⟨(mem_filter.1 hvD).1, fun h => (mem_sdiff.1 h).2 hvD⟩
      have hcov0 : covered F L a0 v := hr2_cov_Y a0 ha0L (by have := hr_bound a0 ha0L; omega) v hvY
      have hvL : v ∉ L := (mem_sdiff.1 (mem_filter.1 hvD).1).2
      have hvo5 : o F L v ≤ 5 := by
        obtain ⟨N, hNA, -, hvN⟩ := hcov0
        have hpos : 1 ≤ (thru (Anc F L) v).card := card_pos.2 ⟨N, mem_thru.2 ⟨hNA, hvN⟩⟩
        have hb := outside_budget g hvL; rw [hseven] at hb; omega
      obtain ⟨-, a1, ha1L, hdem1, hneed1⟩ := mem_filter.1 hvPi
      have hnc1 := (mem_filter.1 hdem1).2.2
      have hr1 : r F L a1 = 2 := by
        have := hr_bound a1 ha1L; unfold need at hneed1; omega
      exact hnc1 (hr2_cov_Y a1 ha1L hr1 v hvY)
    have hPi_eq_S0 : Pi F L = S0 := by
      ext z; simp only [S0, mem_sdiff]
      exact ⟨fun hz => ⟨hz, fun hzD => hD6_not_Pi z hzD hz⟩, fun h => h.1⟩
    have hS0_le3 : S0.card ≤ 3 := by
      rw [card_sdiff_of_subset hS0_sub, hseven] at hY4; omega
    rw [hPi_eq_S0] at h5
    omega

end BridgeAndD6


end EFL13C1Census
