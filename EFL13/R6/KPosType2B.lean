module
public import EFL13.R6.KPosS6Ge2
@[expose] public section

/-!
# Tak II (Type 2B): `|S₆| = 0`, buiten-3-lijn `T* = {x*, u₀, v₀}` volledig gesloten (`KPosType2B`)

Antigravity — Gemini 4 Neon (Extra High), 9 december 2026. Privé en lokaal.

Bewijst onvoorwaardelijk voor elke lineaire ruimte `F` op 13 punten met 6-lijn `L ∈ F`,
`S6 F L = ∅`, buitenpunt `x*` met `o F L x* = 5` op een buiten-3-lijn `T* = {x*, u₀, v₀} ∈ Out F L`,
en `R3.Nonempty` (`∃ a ∈ L, r F L a = 3`):
`type2b_colorable : EFL13Completion.Colorable F`.

Structuur van het bewijs (100% gesloten vorm, nul zoekwerk):
1. `x*` heeft `deg_Anc(x*) = 0`, 4 buiten-2-lijnen `{x*, y}` (`y ∈ rem4 := Y \ {u₀, v₀}`), en `T*`.
2. Elk `a ∈ R3` dekt heel `Y`, heeft één lijn in `rem4` en één lijn door `u₀` naar `rem4`, dus `|R3| ≤ 4`.
3. `D6 F L ⊆ rem4`, `|D6| ∈ {0, 1, 2, 4}`, en `Pi_rem4 ⊆ D6` zodat een maximale buitenmatching
   `M0 ⊆ Out(rem4)` altijd `Pi_rem4` dekt.
4. Kies `Cg ⊆ HY \ M0` (`|Cg| ∈ {0, 1, 2}`, ankerdisjunct):
   * `u = 0` of `remD6 = ∅`: `Cg = ∅`.
   * `remD6 = {z}`: 1 vrije lijn door `z` na keuze van kopieën (`|C_copies| ≤ 4 < 5 = deg_HY(z)`).
   * `remD6 = {z₁, z₂}`: `Cg = {{z₁, z₂}}`, ontweken door alle kopieën (elk `a ∈ R3` heeft 2 geldige kopielijnen).
   * `remD6 = rem4` (`M0 = ∅`, alle 6 randen van `K₄(rem4)` in `Anc`, dus `u ≤ 3`):
     `e₁` = de lijn van `a₀ ∈ R3` in `rem4`, `e₂` = de overstaande rand in `K₄(rem4)` (ander anker!),
     `Cg = {e₁, e₂}`, beide ontweken door alle kopieën, en `{x*, u₀, v₀}` geeft 3 vrije `pm`-punten `≥ u`.
5. Kleuren: `0` op `L, T*, M0`; `1..4` op `{x*, c}` en kopielijn van elk `a ∈ R3`; `12` (`γ`) op `Cg`;
   `5..10` op `HY \ (M0 ∪ C_copies ∪ Cg)` via `hp_sub_r2_six_colorable`!
-/

namespace EFL13Rank6
open Finset LL EFL13C9Census EFL13K0Census EFL13C1Census

/-- **Hoofdstelling voor Tak II (Type 2B):** `|S₆| = 0`, buiten-3-lijn `{x*, u₀, v₀} ∈ Out F L`,
`o F L x* = 5` en minstens één anker met `r F L a = 3`. -/
theorem type2b_colorable {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hS6 : (S6 F L).card = 0)
    {xStar u0 v0 : P}
    (hxStarL : xStar ∉ L) (hu0L : u0 ∉ L) (hv0L : v0 ∉ L)
    (hxu : xStar ≠ u0) (hxv : xStar ≠ v0) (huv : u0 ≠ v0)
    (hTstar : ({xStar, u0, v0} : Line) ∈ Out F L)
    (ho5 : o F L xStar = 5)
    (hR3_ne : (L.filter (fun a => r F L a = 3)).Nonempty) :
    EFL13Completion.Colorable F := by
  classical
  let Tstar : Line := {xStar, u0, v0}
  have hTstar_in_F : Tstar ∈ F := (mem_filter.1 hTstar).1
  have hTstar_neL : Tstar ≠ L := fun h => hxStarL (h ▸ mem_insert_self _ _)
  have hTstar_sdiff : Tstar \ L = Tstar := out_sdiff hTstar
  have hTstar_card : Tstar.card = 3 := by
    rw [card_insert_of_notMem (by simp [hxu, hxv]), card_pair huv]
  have hTstar_Hp : Tstar ∈ Hp F L := out_subset_hp g hTstar
  let Y : Finset P := (univ \ L).erase xStar
  have hxStarX : xStar ∈ univ \ L := mem_sdiff.2 ⟨mem_univ _, hxStarL⟩
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem hxStarX, card_outside_seven h6]
  have hu0Y : u0 ∈ Y := mem_erase.2 ⟨hxu.symm, mem_sdiff.2 ⟨mem_univ _, hu0L⟩⟩
  have hv0Y : v0 ∈ Y := mem_erase.2 ⟨hxv.symm, mem_sdiff.2 ⟨mem_univ _, hv0L⟩⟩
  let rem4 : Finset P := (Y.erase u0).erase v0
  have hrem4_4 : rem4.card = 4 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨huv.symm, hv0Y⟩), card_erase_of_mem hu0Y, hY6]
  have hrem4_sub : rem4 ⊆ Y := (erase_subset _ _).trans (erase_subset _ _)
  -- 1. Structuur van lijnen door xStar: T* en de 4 buiten-2-lijnen {x*, y} (y ∈ rem4), en deg_Anc(x*) = 0!
  have hxStar_lines :
      (thru (Anc F L) xStar).card = 0 ∧
      (∀ y ∈ rem4, ({xStar, y} : Line) ∈ Out F L) ∧
      (∀ M ∈ Hp F L, xStar ∈ M → M = Tstar ∨ ∃ y ∈ rem4, M = {xStar, y}) := by
    have hT_thru : Tstar ∈ thru (Out F L) xStar := mem_thru.2 ⟨hTstar, mem_insert_self _ _⟩
    let O4 : Finset Line := (thru (Out F L) xStar).erase Tstar
    have hO4_4 : O4.card = 4 := by rw [card_erase_of_mem hT_thru]; unfold o at ho5; omega
    have hpd : (O4 : Set Line).PairwiseDisjoint (fun M => M.erase xStar) := by
      intro M hM N hN hne; rw [Function.onFun, disjoint_left]; intro z hzM hzN
      exact hne (g.eq (mem_filter.1 (mem_thru.1 (mem_of_mem_erase hM)).1).1
        (mem_filter.1 (mem_thru.1 (mem_of_mem_erase hN)).1).1 (ne_of_mem_erase hzM).symm
        (mem_thru.1 (mem_of_mem_erase hM)).2 (mem_of_mem_erase hzM)
        (mem_thru.1 (mem_of_mem_erase hN)).2 (mem_of_mem_erase hzN))
    have hsub_rem4 : O4.biUnion (fun M => M.erase xStar) ⊆ rem4 := by
      intro z hz; obtain ⟨M, hM, hzM⟩ := mem_biUnion.1 hz
      have hMO := (mem_thru.1 (mem_of_mem_erase hM)).1
      have hzL : z ∉ L := disjoint_left.1 (mem_filter.1 hMO).2 (mem_of_mem_erase hzM)
      have hzx : z ≠ xStar := ne_of_mem_erase hzM
      have hzu : z ≠ u0 := fun h => ne_of_mem_erase hM
        (g.eq (mem_filter.1 hMO).1 hTstar_in_F hxu (mem_thru.1 (mem_of_mem_erase hM)).2 (h ▸ mem_of_mem_erase hzM)
          (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)))
      have hzv : z ≠ v0 := fun h => ne_of_mem_erase hM
        (g.eq (mem_filter.1 hMO).1 hTstar_in_F hxv (mem_thru.1 (mem_of_mem_erase hM)).2 (h ▸ mem_of_mem_erase hzM)
          (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
      exact mem_erase.2 ⟨hzv, mem_erase.2 ⟨hzu, mem_erase.2 ⟨hzx, mem_sdiff.2 ⟨mem_univ _, hzL⟩⟩⟩⟩
    have hlow4 : 4 ≤ (O4.biUnion (fun M => M.erase xStar)).card := by
      rw [card_biUnion hpd]
      have hsum := card_nsmul_le_sum O4 (fun M => (M.erase xStar).card) 1 (fun M hM => by
        have h2 := g.size M (mem_filter.1 (mem_thru.1 (mem_of_mem_erase hM)).1).1
        rw [card_erase_of_mem (mem_thru.1 (mem_of_mem_erase hM)).2]; omega)
      change O4.card * 1 ≤ _ at hsum; omega
    have hEq_rem4 : O4.biUnion (fun M => M.erase xStar) = rem4 :=
      eq_of_subset_of_card_le hsub_rem4 (by rw [hrem4_4]; exact hlow4)
    have hO4_card1 : ∀ M ∈ O4, (M.erase xStar).card = 1 := fun M hM => by
      by_contra hne
      have hge2 : 2 ≤ (M.erase xStar).card := by
        have h2 := g.size M (mem_filter.1 (mem_thru.1 (mem_of_mem_erase hM)).1).1
        rw [card_erase_of_mem (mem_thru.1 (mem_of_mem_erase hM)).2] at hne ⊢; omega
      have hsum : 5 ≤ ∑ N ∈ O4, (N.erase xStar).card := by
        rw [← add_sum_erase _ _ hM]
        have hrest := card_nsmul_le_sum (O4.erase M) (fun N => (N.erase xStar).card) 1 (fun N hN => by
          have h2 := g.size N (mem_filter.1 (mem_thru.1 (mem_of_mem_erase (mem_of_mem_erase hN))).1).1
          rw [card_erase_of_mem (mem_thru.1 (mem_of_mem_erase (mem_of_mem_erase hN))).2]; omega)
        change (O4.erase M).card * 1 ≤ _ at hrest
        rw [card_erase_of_mem hM, hO4_4] at hrest; omega
      have hcard := congrArg Finset.card hEq_rem4
      rw [card_biUnion hpd, hrem4_4] at hcard; omega
    have hpair_out : ∀ y ∈ rem4, ({xStar, y} : Line) ∈ Out F L := by
      intro y hy
      obtain ⟨M, hM, hyM⟩ := mem_biUnion.1 (hEq_rem4.symm ▸ hy)
      have h1 := hO4_card1 M hM
      have hEq1 : M.erase xStar = {y} := (eq_of_subset_of_card_le (singleton_subset_iff.2 hyM) (by rw [card_singleton, h1])).symm
      have hMeq : M = {xStar, y} := by rw [← insert_erase (mem_thru.1 (mem_of_mem_erase hM)).2, hEq1]
      exact hMeq ▸ (mem_thru.1 (mem_of_mem_erase hM)).1
    have hno_anc : (thru (Anc F L) xStar).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro M hM
      obtain ⟨hMA, hxM⟩ := mem_thru.1 hM
      have h2 := two_sdiff g (mem_union_left _ hMA)
      obtain ⟨y, hyML, hyx⟩ := exists_mem_ne (s := M \ L) (by omega) xStar
      have hyY : y ∈ Y := mem_erase.2 ⟨hyx, mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hyML).2⟩⟩
      by_cases hyu : y = u0
      · have hEq : M = Tstar := g.eq (mem_filter.1 hMA).1 hTstar_in_F hxu hxM (hyu ▸ (mem_sdiff.1 hyML).1)
          (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
        exact disjoint_left.1 anc_disjoint_out hMA (hEq ▸ hTstar)
      by_cases hyv : y = v0
      · have hEq : M = Tstar := g.eq (mem_filter.1 hMA).1 hTstar_in_F hxv hxM (hyv ▸ (mem_sdiff.1 hyML).1)
          (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        exact disjoint_left.1 anc_disjoint_out hMA (hEq ▸ hTstar)
      · have hyR : y ∈ rem4 := mem_erase.2 ⟨hyv, mem_erase.2 ⟨hyu, hyY⟩⟩
        have hEq : M = {xStar, y} := g.eq (mem_filter.1 hMA).1 (mem_filter.1 (hpair_out y hyR)).1 hyx.symm
          hxM (mem_sdiff.1 hyML).1 (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
        exact disjoint_left.1 anc_disjoint_out hMA (hEq ▸ hpair_out y hyR)
    refine ⟨hno_anc, hpair_out, fun M hM hxM => ?_⟩
    rcases hp_cases hM with rfl | hA | hO
    · exact absurd hxM hxStarL
    · exfalso; have hpos : 0 < (thru (Anc F L) xStar).card := card_pos.2 ⟨M, mem_thru.2 ⟨hA, hxM⟩⟩; omega
    · by_cases hMT : M = Tstar
      · exact Or.inl hMT
      · right
        have hMO4 : M ∈ O4 := mem_erase.2 ⟨hMT, mem_thru.2 ⟨hO, hxM⟩⟩
        obtain ⟨y, hyEq⟩ := card_eq_one.1 (hO4_card1 M hMO4)
        have hyM : y ∈ M.erase xStar := hyEq ▸ mem_singleton_self y
        have hyR : y ∈ rem4 := hEq_rem4 ▸ mem_biUnion.2 ⟨M, hMO4, hyM⟩
        exact ⟨y, hyR, by rw [← insert_erase hxM, hyEq]⟩
  obtain ⟨hxStar_noAnc, hxStar_pair, hxStar_hp⟩ := hxStar_lines
  have hxStar_not_anc : ∀ M ∈ Anc F L, xStar ∉ M := fun M hMA hxM => by
    have : 0 < (thru (Anc F L) xStar).card := card_pos.2 ⟨M, mem_thru.2 ⟨hMA, hxM⟩⟩; omega
  let HY : Finset Line := (Hp F L).filter (fun M => M ≠ L ∧ M \ L ⊆ Y)
  have hAnc_HY : ∀ M ∈ Anc F L, M ∈ HY := fun M hMA => by
    have h2 := two_sdiff g (mem_union_left _ hMA)
    have hne : M ≠ L := fun h => by rw [h, sdiff_self] at h2; simp at h2
    exact mem_filter.2 ⟨mem_filter.2 ⟨(mem_filter.1 hMA).1, Or.inr h2⟩, hne,
      fun z hz => mem_erase.2 ⟨fun h => hxStar_not_anc M hMA (h ▸ (mem_sdiff.1 hz).1),
        mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩⟩⟩
  have hHY_not_uv : ∀ M ∈ HY, ¬ (u0 ∈ M ∧ v0 ∈ M) := fun M hM ⟨huM, hvM⟩ => by
    have hEq : M = Tstar := g.eq (mem_filter.1 (mem_filter.1 hM).1).1 hTstar_in_F huv huM hvM
      (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hxY : xStar ∈ Y := (mem_filter.1 hM).2.2 (hEq.symm ▸ mem_sdiff.2 ⟨mem_insert_self _ _, hxStarL⟩)
    exact ne_of_mem_erase hxY rfl
  -- 2. r(a) ≤ 3 voor alle a ∈ L, elk a ∈ R3 dekt heel Y met 3 lijnen van grootte 2, en |R3| ≤ 4!
  have hr_le3 : ∀ a ∈ L, r F L a ≤ 3 := fun a ha => by
    have hpd : (thru (Anc F L) a : Set Line).PairwiseDisjoint (fun M => M \ L) := by
      intro M hM N hN hne; rw [Function.onFun, disjoint_left]; intro z hzM hzN
      have hza : z ≠ a := fun h => (mem_sdiff.1 hzM).2 (h ▸ ha)
      exact hne (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1 hza
        (mem_sdiff.1 hzM).1 (mem_thru.1 hM).2 (mem_sdiff.1 hzN).1 (mem_thru.1 hN).2)
    have hsub : (thru (Anc F L) a).biUnion (fun M => M \ L) ⊆ Y := fun z hz => by
      obtain ⟨M, hMa, hzM⟩ := mem_biUnion.1 hz; exact (mem_filter.1 (hAnc_HY M (mem_thru.1 hMa).1)).2.2 hzM
    have h2 : 2 * r F L a ≤ ((thru (Anc F L) a).biUnion (fun M => M \ L)).card := by
      rw [card_biUnion hpd]
      have hsum := card_nsmul_le_sum (thru (Anc F L) a) (fun M => (M \ L).card) 2 (fun M hM =>
        two_sdiff g (mem_union_left _ (mem_thru.1 hM).1))
      change r F L a * 2 ≤ _ at hsum; omega
    have := h2.trans (card_le_card hsub); omega
  let R3 : Finset P := L.filter (fun a => r F L a = 3)
  let R2 : Finset P := L.filter (fun a => r F L a = 2)
  have hR3_part : ∀ a ∈ R3,
      (thru (Anc F L) a).biUnion (fun M => M \ L) = Y ∧
      (∀ M ∈ thru (Anc F L) a, (M \ L).card = 2) ∧
      (∀ M ∈ thru (Anc F L) a, ∀ N ∈ thru (Anc F L) a, M ≠ N → Disjoint (M \ L) (N \ L)) := by
    intro a ha
    have haL := (mem_filter.1 ha).1; have hra3 := (mem_filter.1 ha).2
    have hpd : (thru (Anc F L) a : Set Line).PairwiseDisjoint (fun M => M \ L) := by
      intro M hM N hN hne; rw [Function.onFun, disjoint_left]; intro z hzM hzN
      have hza : z ≠ a := fun h => (mem_sdiff.1 hzM).2 (h ▸ haL)
      exact hne (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1 hza
        (mem_sdiff.1 hzM).1 (mem_thru.1 hM).2 (mem_sdiff.1 hzN).1 (mem_thru.1 hN).2)
    have hsub : (thru (Anc F L) a).biUnion (fun M => M \ L) ⊆ Y := fun z hz => by
      obtain ⟨M, hMa, hzM⟩ := mem_biUnion.1 hz; exact (mem_filter.1 (hAnc_HY M (mem_thru.1 hMa).1)).2.2 hzM
    have hlow : 6 ≤ ((thru (Anc F L) a).biUnion (fun M => M \ L)).card := by
      rw [card_biUnion hpd]
      have hsum := card_nsmul_le_sum (thru (Anc F L) a) (fun M => (M \ L).card) 2 (fun M hM =>
        two_sdiff g (mem_union_left _ (mem_thru.1 hM).1))
      change r F L a * 2 ≤ _ at hsum; omega
    have hEqY : (thru (Anc F L) a).biUnion (fun M => M \ L) = Y := eq_of_subset_of_card_le hsub (by omega)
    refine ⟨hEqY, fun M hMa => ?_, fun M hM N hN hne => hpd hM hN hne⟩
    by_contra hne2
    have hge3 : 3 ≤ (M \ L).card := by have := two_sdiff g (mem_union_left _ (mem_thru.1 hMa).1); omega
    have hsum7 : 7 ≤ ∑ N ∈ thru (Anc F L) a, (N \ L).card := by
      rw [← add_sum_erase _ _ hMa]
      have hrest := card_nsmul_le_sum ((thru (Anc F L) a).erase M) (fun N => (N \ L).card) 2 (fun N hN =>
        two_sdiff g (mem_union_left _ (mem_thru.1 (mem_of_mem_erase hN)).1))
      change ((thru (Anc F L) a).erase M).card * 2 ≤ _ at hrest
      rw [card_erase_of_mem hMa] at hrest; unfold r at hra3; omega
    have hc := congrArg Finset.card hEqY; rw [card_biUnion hpd, hY6] at hc; omega
  have hR3_le4 : R3.card ≤ 4 := by
    -- Elk a ∈ R3 paart u0 met een uniek punt y ∈ rem4; verschillende a ≠ b geven verschillende punten y!
    have hmap : ∀ a ∈ R3, ∃ y ∈ rem4, ∃ M ∈ thru (Anc F L) a, u0 ∈ M ∧ y ∈ M := fun a ha => by
      obtain ⟨hEqY, h2, _⟩ := hR3_part a ha
      obtain ⟨M, hMa, hu0M⟩ := mem_biUnion.1 (hEqY.symm ▸ hu0Y)
      obtain ⟨y, hyML, hyu0⟩ := exists_mem_ne (s := M \ L) (by rw [h2 M hMa]; omega) u0
      have hyY : y ∈ Y := (mem_filter.1 (hAnc_HY M (mem_thru.1 hMa).1)).2.2 hyML
      have hyv0 : y ≠ v0 := fun h => hHY_not_uv M (hAnc_HY M (mem_thru.1 hMa).1) ⟨(mem_sdiff.1 hu0M).1, h ▸ (mem_sdiff.1 hyML).1⟩
      exact ⟨y, mem_erase.2 ⟨hyv0, mem_erase.2 ⟨hyu0, hyY⟩⟩, M, hMa, (mem_sdiff.1 hu0M).1, (mem_sdiff.1 hyML).1⟩
    have hle : R3.card ≤ rem4.card := by
      refine countVia R3 rem4 (fun a y => ∃ M ∈ thru (Anc F L) a, u0 ∈ M ∧ y ∈ M) hmap ?_
      intro a ha b hb y hy ⟨Ma, hMa, hu0a, hya⟩ ⟨Mb, hMb, hu0b, hyb⟩
      have hyu : y ≠ u0 := ne_of_mem_erase (mem_of_mem_erase hy)
      have hMab : Ma = Mb := g.eq (mem_filter.1 (mem_thru.1 hMa).1).1 (mem_filter.1 (mem_thru.1 hMb).1).1 hyu hya hu0a hyb hu0b
      by_contra hab
      exact (mem_filter.1 (mem_thru.1 hMa).1).2.1
        (g.eq (mem_filter.1 (mem_thru.1 hMa).1).1 hL hab (mem_thru.1 hMa).2 (hMab ▸ (mem_thru.1 hMb).2)
          (mem_filter.1 ha).1 (mem_filter.1 hb).1)
    omega
  have hu_le5 : u F L ≤ 5 := by
    obtain ⟨a0, ha0⟩ := hR3_ne
    have hpos : 1 ≤ (L.filter (fun a => 0 < r F L a)).card :=
      card_pos.2 ⟨a0, mem_filter.2 ⟨(mem_filter.1 ha0).1, by have := (mem_filter.1 ha0).2; omega⟩⟩
    unfold u; omega
  -- 3. D6 ⊆ rem4 en |D6| ∈ {0, 1, 2, 4}, en Pi ∩ rem4 ⊆ D6!
  have hD6_sub : D6 F L ⊆ rem4 := by
    intro z hz
    have hzX := (mem_filter.1 hz).1
    have hnotT : z ∉ Tstar := fun hzT => by
      have h2 := d6_all_pairs g h6 hz hTstar_Hp hTstar_neL hzT
      rw [hTstar_sdiff, hTstar_card] at h2; omega
    have hzx : z ≠ xStar := fun h => hnotT (h ▸ mem_insert_self _ _)
    have hzu : z ≠ u0 := fun h => hnotT (h ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hzv : z ≠ v0 := fun h => hnotT (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    exact mem_erase.2 ⟨hzv, mem_erase.2 ⟨hzu, mem_erase.2 ⟨hzx, hzX⟩⟩⟩
  have hD6_ne3 : (D6 F L).card ≠ 3 := by
    intro h3
    obtain ⟨Q, hQHp, _, hQeq⟩ := d6_card_three_is_quad g h6 h3
    have hQF := (mem_filter.1 hQHp).1
    have hQ4 : (Q \ L).card = 4 := by
      rw [hQeq, card_sdiff_of_subset (show D6 F L ⊆ univ \ L from filter_subset _ _), card_outside_seven h6, h3]
    have hxQ : xStar ∈ Q := (mem_sdiff.1 (hQeq.symm ▸ mem_sdiff.2 ⟨hxStarX, fun h => ne_of_mem_erase (hrem4_sub (hD6_sub h)) rfl⟩)).1
    have huQ : u0 ∈ Q := (mem_sdiff.1 (hQeq.symm ▸ mem_sdiff.2 ⟨mem_of_mem_erase hu0Y, fun h => ne_of_mem_erase (mem_of_mem_erase (hD6_sub h)) rfl⟩)).1
    have hEq : Q = Tstar := g.eq hQF hTstar_in_F hxu hxQ huQ (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
    rw [hEq, hTstar_sdiff, hTstar_card] at hQ4; omega
  have hD6_le4 : (D6 F L).card ≤ 4 := (card_le_card hD6_sub).trans (by omega)
  have hPi_rem4_sub_D6 : (Pi F L) ∩ rem4 ⊆ D6 F L := by
    intro y hy
    obtain ⟨hyPi, hyR⟩ := mem_inter.1 hy
    obtain ⟨hyX, a, haL, ha_dem, hneed⟩ := mem_filter.1 hyPi
    have hyL := (mem_sdiff.1 hyX).2
    have ho_le5 : o F L y ≤ 5 := by
      have hb := outside_budget g hyL; rw [card_outside_seven h6] at hb
      have hne6 : o F L y ≠ 6 := fun h => by
        have hpos : 0 < (S6 F L).card := card_pos.2 ⟨y, mem_s6.2 ⟨hyL, h⟩⟩; omega
      omega
    have hra_le2 : r F L a ≤ 2 := by
      by_contra hgt; have haR3 : a ∈ R3 := mem_filter.2 ⟨haL, by have := hr_le3 a haL; omega⟩
      obtain ⟨hEqY, _, _⟩ := hR3_part a haR3
      obtain ⟨M, hMa, hyM⟩ := mem_biUnion.1 (hEqY.symm ▸ hrem4_sub hyR)
      exact (mem_filter.1 ha_dem).2.2 ⟨M, (mem_thru.1 hMa).1, (mem_thru.1 hMa).2, (mem_sdiff.1 hyM).1⟩
    unfold need at hneed
    have ho5y : o F L y = 5 := by omega
    obtain ⟨a0, ha0⟩ := hR3_ne
    obtain ⟨hEqY0, _, _⟩ := hR3_part a0 ha0
    obtain ⟨M0, hM0a, hyM0⟩ := mem_biUnion.1 (hEqY0.symm ▸ hrem4_sub hyR)
    have hdeg_ge1 : 1 ≤ (thru (Anc F L) y).card := card_pos.2 ⟨M0, mem_thru.2 ⟨(mem_thru.1 hM0a).1, (mem_sdiff.1 hyM0).1⟩⟩
    have hb := outside_budget g hyL; rw [card_outside_seven h6] at hb
    exact mem_filter.2 ⟨hyX, by omega⟩
  -- 4. Maximale matching M0 ⊆ Out_rem4 die Pi ∩ rem4 dekt!
  let OutRem4 : Finset Line := (Out F L).filter (fun M => M \ L ⊆ rem4)
  have hOutRem4_HY : ∀ M ∈ OutRem4, M ∈ HY := fun M hM => by
    have hO := (mem_filter.1 hM).1; have h2 := two_sdiff g (mem_union_right _ hO)
    exact mem_filter.2 ⟨out_subset_hp g hO, fun h => by rw [h, sdiff_self] at h2; simp at h2, (mem_filter.1 hM).2.trans hrem4_sub⟩
  have hex_M0 : ∃ M0 ⊆ OutRem4,
      (∀ A ∈ M0, ∀ B ∈ M0, A ≠ B → Disjoint A B) ∧
      (∀ y ∈ (Pi F L) ∩ rem4, ∃ M ∈ M0, y ∈ M) ∧
      (∀ E ∈ OutRem4, ∃ M ∈ M0, ¬ Disjoint E M) := by
    let S := (Pi F L) ∩ rem4
    -- Helper: elk y ∈ S zit in D6, heeft 1 Anc-lijn (van a0 ∈ R3!), en voor elke z ∈ rem4 \ {y} is {y, z} ∈ Anc ∨ {y, z} ∈ OutRem4!
    obtain ⟨a0, ha0⟩ := hR3_ne
    obtain ⟨hEqY0, h2_0, hdisj_0⟩ := hR3_part a0 ha0
    have hS_deg1 : ∀ y ∈ S, (thru (Anc F L) y).card = 1 := fun y hy => by
      have hyD := hPi_rem4_sub_D6 hy
      have hyPi := (mem_inter.1 hy).1
      obtain ⟨hyX, a, haL, ha_dem, hneed⟩ := mem_filter.1 hyPi
      have hra_le2 : r F L a ≤ 2 := by
        by_contra hgt; have haR3 : a ∈ R3 := mem_filter.2 ⟨haL, by have := hr_le3 a haL; omega⟩
        obtain ⟨hEqY, _, _⟩ := hR3_part a haR3
        obtain ⟨M, hMa, hyM⟩ := mem_biUnion.1 (hEqY.symm ▸ hrem4_sub (mem_inter.1 hy).2)
        exact (mem_filter.1 ha_dem).2.2 ⟨M, (mem_thru.1 hMa).1, (mem_thru.1 hMa).2, (mem_sdiff.1 hyM).1⟩
      have ho_le5 : o F L y ≤ 5 := by
        have hb := outside_budget g (mem_sdiff.1 hyX).2; rw [card_outside_seven h6] at hb
        have hne6 : o F L y ≠ 6 := fun h => by have : 0 < (S6 F L).card := card_pos.2 ⟨y, mem_s6.2 ⟨(mem_sdiff.1 hyX).2, h⟩⟩; omega
        omega
      unfold need at hneed
      have h6y := (mem_filter.1 hyD).2; omega
    have hS_pair_or : ∀ y ∈ S, ∀ z ∈ rem4, y ≠ z →
        ({y, z} : Line) ∈ OutRem4 ∨ (∃ M ∈ thru (Anc F L) a0, y ∈ M ∧ z ∈ M) := by
      intro y hy z hz hyz
      have hyD := hPi_rem4_sub_D6 hy
      have hzL := (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub hz))).2
      obtain ⟨N, hNH, hNL, hNeq⟩ := d6_pair_line g h6 hyD hzL hyz
      rcases hp_cases hNH with rfl | hA | hO
      · exact absurd rfl hNL
      · right
        obtain ⟨M0, hM0a, hyM0⟩ := mem_biUnion.1 (hEqY0.symm ▸ hrem4_sub (mem_inter.1 hy).2)
        have hNM0 : N = M0 := card_le_one.1 (by rw [hS_deg1 y hy]) N
          (mem_thru.2 ⟨hA, (mem_sdiff.1 (hNeq.symm ▸ mem_insert_self _ _)).1⟩)
          M0 (mem_thru.2 ⟨(mem_thru.1 hM0a).1, (mem_sdiff.1 hyM0).1⟩)
        exact ⟨M0, hM0a, (mem_sdiff.1 hyM0).1, hNM0 ▸ (mem_sdiff.1 (hNeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
      · left
        have hNpair : N = {y, z} := by rw [← out_sdiff hO, hNeq]
        refine mem_filter.2 ⟨hNpair ▸ hO, ?_⟩
        rw [← hNpair, hNeq]; intro w hw
        rcases mem_insert.1 hw with rfl | hw; exact (mem_inter.1 hy).2; rw [mem_singleton.1 hw]; exact hz
    -- Helper: breid elke matching M0 ⊆ OutRem4 die S dekt uit tot een MAXIMALE matching in OutRem4!
    have hmax_of : ∀ M0 ⊆ OutRem4, (∀ A ∈ M0, ∀ B ∈ M0, A ≠ B → Disjoint A B) →
        (∀ y ∈ S, ∃ M ∈ M0, y ∈ M) →
        ∃ M1 ⊆ OutRem4, (∀ A ∈ M1, ∀ B ∈ M1, A ≠ B → Disjoint A B) ∧
          (∀ y ∈ S, ∃ M ∈ M1, y ∈ M) ∧ (∀ E ∈ OutRem4, ∃ M ∈ M1, ¬ Disjoint E M) := by
      intro M0 hsub hpd hcov
      by_cases h1 : ∀ E ∈ OutRem4, ∃ M ∈ M0, ¬ Disjoint E M
      · exact ⟨M0, hsub, hpd, hcov, h1⟩
      · push Not at h1; obtain ⟨E1, hE1, hE1d⟩ := h1
        let M1 := insert E1 M0
        have hsub1 : M1 ⊆ OutRem4 := insert_subset hE1 hsub
        have hpd1 : ∀ A ∈ M1, ∀ B ∈ M1, A ≠ B → Disjoint A B := by
          intro A hA B hB hne
          rcases mem_insert.1 hA with hAE | hAM <;> rcases mem_insert.1 hB with hBE | hBM
          · exact absurd (hAE.trans hBE.symm) hne
          · exact hAE ▸ hE1d B hBM
          · exact (hBE ▸ hE1d A hAM).symm
          · exact hpd A hAM B hBM hne
        have hcov1 : ∀ y ∈ S, ∃ M ∈ M1, y ∈ M := fun y hy => by
          obtain ⟨M, hM, hyM⟩ := hcov y hy; exact ⟨M, mem_insert_of_mem hM, hyM⟩
        by_cases h2 : ∀ E ∈ OutRem4, ∃ M ∈ M1, ¬ Disjoint E M
        · exact ⟨M1, hsub1, hpd1, hcov1, h2⟩
        · push Not at h2; obtain ⟨E2, hE2, hE2d⟩ := h2
          let M2 := insert E2 M1
          have hsub2 : M2 ⊆ OutRem4 := insert_subset hE2 hsub1
          have hpd2 : ∀ A ∈ M2, ∀ B ∈ M2, A ≠ B → Disjoint A B := by
            intro A hA B hB hne
            rcases mem_insert.1 hA with hAE | hAM <;> rcases mem_insert.1 hB with hBE | hBM
            · exact absurd (hAE.trans hBE.symm) hne
            · exact hAE ▸ hE2d B hBM
            · exact (hBE ▸ hE2d A hAM).symm
            · exact hpd1 A hAM B hBM hne
          have hcov2 : ∀ y ∈ S, ∃ M ∈ M2, y ∈ M := fun y hy => by
            obtain ⟨M, hM, hyM⟩ := hcov1 y hy; exact ⟨M, mem_insert_of_mem hM, hyM⟩
          -- |M2| ≥ 2 met disjuncte lijnen in rem4 (4 punten), dus elke E ∈ OutRem4 snijdt M2!
          have hE12 : E1 ≠ E2 := fun h => by
            have h2s := two_sdiff g (mem_union_right _ (mem_filter.1 hE1).1)
            obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < (E1 \ L).card)
            exact disjoint_left.1 (hE2d E1 (mem_insert_self _ _)) (h ▸ (mem_sdiff.1 hp).1) (mem_sdiff.1 hp).1
          refine ⟨M2, hsub2, hpd2, hcov2, fun E hE => ?_⟩
          by_contra hnone; push Not at hnone
          have hE_disj : Disjoint (E \ L) ((E1 \ L) ∪ (E2 \ L)) := by
            rw [disjoint_union_right]
            exact ⟨(hnone E1 (mem_insert_of_mem (mem_insert_self _ _))).mono sdiff_subset sdiff_subset,
              (hnone E2 (mem_insert_self _ _)).mono sdiff_subset sdiff_subset⟩
          have h12_disj : Disjoint (E1 \ L) (E2 \ L) := (hE2d E1 (mem_insert_self _ _)).symm.mono sdiff_subset sdiff_subset
          have hu6 := card_le_card (union_subset (mem_filter.1 hE).2 (union_subset (mem_filter.1 hE1).2 (mem_filter.1 hE2).2))
          rw [card_union_of_disjoint hE_disj, card_union_of_disjoint h12_disj, hrem4_4] at hu6
          have := two_sdiff g (mem_union_right _ (mem_filter.1 hE).1)
          have := two_sdiff g (mem_union_right _ (mem_filter.1 hE1).1)
          have := two_sdiff g (mem_union_right _ (mem_filter.1 hE2).1); omega
    -- Bouw nu een startmatching die S dekt (|S| ∈ {0, 1, 2, 3, 4}):
    have hS_le4 : S.card ≤ 4 := (card_le_card inter_subset_right).trans (by omega)
    by_cases hS0 : S.card = 0
    · exact hmax_of ∅ (empty_subset _) (by simp) (fun y hy => absurd (card_eq_zero.1 hS0 ▸ hy) (notMem_empty _))
    by_cases hS1 : S.card = 1
    · obtain ⟨y1, hy1Eq⟩ := card_eq_one.1 hS1
      have hy1S : y1 ∈ S := hy1Eq ▸ mem_singleton_self y1
      -- a0 heeft hoogstens 1 partner van y1 in rem4, dus er zijn ≥ 2 andere punten z ∈ rem4 \ {y1} met {y1, z} ∈ OutRem4!
      obtain ⟨M0, hM0a, hy1M0⟩ := mem_biUnion.1 (hEqY0.symm ▸ hrem4_sub (mem_inter.1 hy1S).2)
      obtain ⟨z1, hz1R, hz1M0⟩ : ∃ z ∈ rem4.erase y1, z ∉ M0 := by
        have hsub : (rem4.erase y1) ∩ (M0 \ L) ⊆ (M0 \ L).erase y1 := fun z hz =>
          mem_erase.2 ⟨ne_of_mem_erase (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩
        have hle1 : ((rem4.erase y1) ∩ (M0 \ L)).card ≤ 1 := (card_le_card hsub).trans (by
          rw [card_erase_of_mem hy1M0, h2_0 M0 hM0a])
        have hpos : 0 < ((rem4.erase y1) \ (M0 \ L)).card := by
          have := card_sdiff_add_card_inter (rem4.erase y1) (M0 \ L)
          rw [card_erase_of_mem (mem_inter.1 hy1S).2, hrem4_4] at this; omega
        obtain ⟨z, hz⟩ := card_pos.1 hpos
        exact ⟨z, (mem_sdiff.1 hz).1, fun hzM => (mem_sdiff.1 hz).2 (mem_sdiff.2 ⟨hzM, (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub (mem_of_mem_erase (mem_sdiff.1 hz).1)))).2⟩)⟩
      have he1 : ({y1, z1} : Line) ∈ OutRem4 := by
        rcases hS_pair_or y1 hy1S z1 (mem_of_mem_erase hz1R) (ne_of_mem_erase hz1R).symm with hO | ⟨M', hM'a, hy1M', hz1M'⟩
        · exact hO
        · exfalso
          have hEqM : M' = M0 := by
            by_contra hne
            exact disjoint_left.1 (hdisj_0 M' hM'a M0 hM0a hne)
              (mem_sdiff.2 ⟨hy1M', (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub (mem_inter.1 hy1S).2))).2⟩) hy1M0
          exact hz1M0 (hEqM ▸ hz1M')
      exact hmax_of {{y1, z1}} (singleton_subset_iff.2 he1)
        (fun A hA B hB hne => absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne)
        (fun y hy => ⟨{y1, z1}, mem_singleton_self _, (mem_singleton.1 (hy1Eq ▸ hy)) ▸ mem_insert_self _ _⟩)
    by_cases hS2 : S.card = 2
    · obtain ⟨y1, y2, hy12, hSeq⟩ := card_eq_two.1 hS2
      have hy1S : y1 ∈ S := hSeq ▸ mem_insert_self _ _
      have hy2S : y2 ∈ S := hSeq ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases hS_pair_or y1 hy1S y2 (mem_inter.1 hy2S).2 hy12 with hO12 | ⟨M0, hM0a, hy1M0, hy2M0⟩
      · exact hmax_of {{y1, y2}} (singleton_subset_iff.2 hO12)
          (fun A hA B hB hne => absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne)
          (fun y hy => by
            refine ⟨{y1, y2}, mem_singleton_self _, ?_⟩
            rcases mem_insert.1 (hSeq ▸ hy) with rfl | h
            · exact mem_insert_self _ _
            · rw [mem_singleton.1 h]; exact mem_insert_of_mem (mem_singleton_self _))
      · -- {y1, y2} = M0 \ L (van a0 ∈ R3), dus alle 4 randen naar rem4 \ {y1, y2} = {p, q} zitten in OutRem4!
        have hrem2 : ((rem4.erase y1).erase y2).card = 2 := by
          rw [card_erase_of_mem (mem_erase.2 ⟨hy12.symm, (mem_inter.1 hy2S).2⟩), card_erase_of_mem (mem_inter.1 hy1S).2, hrem4_4]
        obtain ⟨p, q, hpq, hpqEq⟩ := card_eq_two.1 hrem2
        have hpR : p ∈ rem4 := mem_of_mem_erase (mem_of_mem_erase (hpqEq ▸ mem_insert_self _ _))
        have hqR : q ∈ rem4 := mem_of_mem_erase (mem_of_mem_erase (hpqEq ▸ mem_insert_of_mem (mem_singleton_self _)))
        have hy1p : y1 ≠ p := (ne_of_mem_erase (mem_of_mem_erase (hpqEq ▸ mem_insert_self _ _))).symm
        have hy2p : y2 ≠ p := (ne_of_mem_erase (hpqEq ▸ mem_insert_self _ _)).symm
        have hy1q : y1 ≠ q := (ne_of_mem_erase (mem_of_mem_erase (hpqEq ▸ mem_insert_of_mem (mem_singleton_self _)))).symm
        have hy2q : y2 ≠ q := (ne_of_mem_erase (hpqEq ▸ mem_insert_of_mem (mem_singleton_self _))).symm
        have hM0_eq : M0 \ L = {y1, y2} := (eq_of_subset_of_card_le (fun z hz => by
          rcases mem_insert.1 hz with rfl | hz
          · exact mem_sdiff.2 ⟨hy1M0, (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub (mem_inter.1 hy1S).2))).2⟩
          · rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hy2M0, (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub (mem_inter.1 hy2S).2))).2⟩)
          (by rw [card_pair hy12, h2_0 M0 hM0a])).symm
        have he1 : ({y1, p} : Line) ∈ OutRem4 := by
          rcases hS_pair_or y1 hy1S p hpR hy1p with hO | ⟨M', hM'a, hy1M', hpM'⟩
          · exact hO
          · exfalso
            have hEqM : M' = M0 := by
              by_contra hne; exact disjoint_left.1 (hdisj_0 M' hM'a M0 hM0a hne)
                (mem_sdiff.2 ⟨hy1M', (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub (mem_inter.1 hy1S).2))).2⟩)
                (mem_sdiff.2 ⟨hy1M0, (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub (mem_inter.1 hy1S).2))).2⟩)
            have hp12 : p ∈ ({y1, y2} : Finset P) := hM0_eq ▸ hEqM ▸ mem_sdiff.2 ⟨hpM', (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub hpR))).2⟩
            rcases mem_insert.1 hp12 with h | h; exact hy1p h.symm; exact hy2p (mem_singleton.1 h).symm
        have he2 : ({y2, q} : Line) ∈ OutRem4 := by
          rcases hS_pair_or y2 hy2S q hqR hy2q with hO | ⟨M', hM'a, hy2M', hqM'⟩
          · exact hO
          · exfalso
            have hEqM : M' = M0 := by
              by_contra hne; exact disjoint_left.1 (hdisj_0 M' hM'a M0 hM0a hne)
                (mem_sdiff.2 ⟨hy2M', (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub (mem_inter.1 hy2S).2))).2⟩)
                (mem_sdiff.2 ⟨hy2M0, (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub (mem_inter.1 hy2S).2))).2⟩)
            have hq12 : q ∈ ({y1, y2} : Finset P) := hM0_eq ▸ hEqM ▸ mem_sdiff.2 ⟨hqM', (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub hqR))).2⟩
            rcases mem_insert.1 hq12 with h | h; exact hy1q h.symm; exact hy2q (mem_singleton.1 h).symm
        have hdisj12 : Disjoint ({y1, p} : Line) {y2, q} := by
          rw [disjoint_left]; intro z hz1 hz2
          rcases mem_insert.1 hz1 with rfl | hz1 <;> rcases mem_insert.1 hz2 with hz2 | hz2
          · exact hy12 hz2
          · exact hy1q (mem_singleton.1 hz2)
          · exact hy2p ((mem_singleton.1 hz1).symm.trans hz2).symm
          · exact hpq ((mem_singleton.1 hz1).symm.trans (mem_singleton.1 hz2))
        exact hmax_of {{y1, p}, {y2, q}} (by intro M hM; rcases mem_insert.1 hM with rfl | h; exact he1; rw [mem_singleton.1 h]; exact he2)
          (fun A hA B hB hne => by
            rcases mem_insert.1 hA with hA' | hA' <;> rcases mem_insert.1 hB with hB' | hB'
            · exact absurd (hA'.trans hB'.symm) hne
            · rw [hA', mem_singleton.1 hB']; exact hdisj12
            · rw [mem_singleton.1 hA', hB']; exact hdisj12.symm
            · exact absurd ((mem_singleton.1 hA').trans (mem_singleton.1 hB').symm) hne)
          (fun y hy => by
            rcases mem_insert.1 (hSeq ▸ hy) with hy1 | h
            · rw [hy1]; exact ⟨{y1, p}, mem_insert_self _ _, mem_insert_self _ _⟩
            · rw [mem_singleton.1 h]; exact ⟨{y2, q}, mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _⟩)
    · -- |S| ∈ {3, 4}: we kunnen heel rem4 (4 punten!) met een perfecte 2-matching in OutRem4 dekken!
      have hSge3 : 3 ≤ S.card := by omega
      obtain ⟨S3, hS3sub, hS3c⟩ := exists_subset_card_eq hSge3
      obtain ⟨y1, hy1_3⟩ := card_pos.1 (by omega : 0 < S3.card)
      obtain ⟨y2, y3, hy23, hS3rem⟩ := card_eq_two.1 (show (S3.erase y1).card = 2 by rw [card_erase_of_mem hy1_3, hS3c])
      have hy1S : y1 ∈ S := hS3sub hy1_3
      have hy2S : y2 ∈ S := hS3sub (mem_of_mem_erase (hS3rem ▸ mem_insert_self _ _))
      have hy3S : y3 ∈ S := hS3sub (mem_of_mem_erase (hS3rem ▸ mem_insert_of_mem (mem_singleton_self _)))
      have hy12 : y1 ≠ y2 := (ne_of_mem_erase (hS3rem ▸ mem_insert_self _ _)).symm
      have hy13 : y1 ≠ y3 := (ne_of_mem_erase (hS3rem ▸ mem_insert_of_mem (mem_singleton_self _))).symm
      have hS3_eq : S3 = {y1, y2, y3} := by rw [← insert_erase hy1_3, hS3rem]
      have hrem1 : (rem4 \ S3).card = 1 := by rw [card_sdiff_of_subset (hS3sub.trans inter_subset_right), hrem4_4, hS3c]
      obtain ⟨w, hwEq⟩ := card_eq_one.1 hrem1
      have hwR : w ∈ rem4 := (mem_sdiff.1 (hwEq ▸ mem_singleton_self w)).1
      have hw_notS3 : w ∉ S3 := (mem_sdiff.1 (hwEq ▸ mem_singleton_self w)).2
      have hy1w : y1 ≠ w := fun h => hw_notS3 (h ▸ hy1_3)
      have hy2w : y2 ≠ w := fun h => hw_notS3 (h ▸ mem_of_mem_erase (hS3rem ▸ mem_insert_self _ _))
      have hy3w : y3 ≠ w := fun h => hw_notS3 (h ▸ mem_of_mem_erase (hS3rem ▸ mem_insert_of_mem (mem_singleton_self _)))
      have hrem4_eq : rem4 = {y1, y2, y3, w} := eq_of_subset_of_card_le
        (fun z hz => by
          by_cases hzS3 : z ∈ S3
          · rw [hS3_eq] at hzS3; rcases mem_insert.1 hzS3 with rfl | hzS3
            · exact mem_insert_self _ _
            rcases mem_insert.1 hzS3 with rfl | hzS3
            · exact mem_insert_of_mem (mem_insert_self _ _)
            · rw [mem_singleton.1 hzS3]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
          · have hzw : z = w := mem_singleton.1 (hwEq ▸ mem_sdiff.2 ⟨hz, hzS3⟩)
            rw [hzw]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
        (by rw [card_insert_of_notMem (by simp [hy12, hy13, hy1w]), card_insert_of_notMem (by simp [hy23, hy2w]), card_pair hy3w, hrem4_4])
      -- a0 ∈ R3 heeft precies één lijn binnen rem4 (hoogstens 1 paar in K₄(rem4) is in a0!).
      -- Alle overige 5 randen van K₄(rem4) die een punt van S3 raken zitten in OutRem4!
      -- Dus K₄({y1, y2, y3, w}) \ {de ene lijn van a0} bevat altijd één van de 3 perfecte matchings:
      --   {{y1, y2}, {y3, w}}, {{y1, y3}, {y2, w}}, {{y1, w}, {y2, y3}}!
      have hcov_all : ∀ e1 e2 : Line, e1 ∈ OutRem4 → e2 ∈ OutRem4 → Disjoint e1 e2 →
          (∀ z ∈ rem4, z ∈ e1 ∨ z ∈ e2) →
          ∃ M1 ⊆ OutRem4, (∀ A ∈ M1, ∀ B ∈ M1, A ≠ B → Disjoint A B) ∧
            (∀ y ∈ S, ∃ M ∈ M1, y ∈ M) ∧ (∀ E ∈ OutRem4, ∃ M ∈ M1, ¬ Disjoint E M) := fun e1 e2 he1 he2 hd hcov =>
        hmax_of {e1, e2} (by intro M hM; rcases mem_insert.1 hM with rfl | h; exact he1; rw [mem_singleton.1 h]; exact he2)
          (fun A hA B hB hne => by
            rcases mem_insert.1 hA with hA' | hA' <;> rcases mem_insert.1 hB with hB' | hB'
            · exact absurd (hA'.trans hB'.symm) hne
            · rw [hA', mem_singleton.1 hB']; exact hd
            · rw [mem_singleton.1 hA', hB']; exact hd.symm
            · exact absurd ((mem_singleton.1 hA').trans (mem_singleton.1 hB').symm) hne)
          (fun y hy => by
            rcases hcov y (mem_inter.1 hy).2 with h | h
            · exact ⟨e1, mem_insert_self _ _, h⟩
            · exact ⟨e2, mem_insert_of_mem (mem_singleton_self _), h⟩)
      have hdisj_pm : ∀ p1 q1 p2 q2 : P, p1 ≠ p2 → p1 ≠ q2 → q1 ≠ p2 → q1 ≠ q2 → Disjoint ({p1, q1} : Line) {p2, q2} := by
        intro p1 q1 p2 q2 h1 h2 h3 h4; rw [disjoint_left]; intro z hz1 hz2
        rcases mem_insert.1 hz1 with rfl | hz1 <;> rcases mem_insert.1 hz2 with hz2 | hz2
        · exact h1 hz2
        · exact h2 (mem_singleton.1 hz2)
        · exact h3 ((mem_singleton.1 hz1).symm.trans hz2)
        · exact h4 ((mem_singleton.1 hz1).symm.trans (mem_singleton.1 hz2))
      have hnot_same_adj : ∀ p ∈ S, ∀ q ∈ rem4, p ≠ q → ∀ r ∈ rem4, p ≠ r → q ≠ r →
          (∃ M ∈ thru (Anc F L) a0, p ∈ M ∧ q ∈ M) → ({p, r} : Line) ∈ OutRem4 := by
        intro p hp q hq hpq r hr hpr hqr ⟨M, hMa, hpM, hqM⟩
        rcases hS_pair_or p hp r hr hpr with hO | ⟨M', hM'a, hpM', hrM'⟩
        · exact hO
        · exfalso
          have hEqM : M' = M := by
            by_contra hne; exact disjoint_left.1 (hdisj_0 M' hM'a M hMa hne)
              (mem_sdiff.2 ⟨hpM', (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub (mem_inter.1 hp).2))).2⟩)
              (mem_sdiff.2 ⟨hpM, (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub (mem_inter.1 hp).2))).2⟩)
          have hM_eq : M \ L = {p, q} := (eq_of_subset_of_card_le (fun z hz => by
            rcases mem_insert.1 hz with rfl | hz
            · exact mem_sdiff.2 ⟨hpM, (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub (mem_inter.1 hp).2))).2⟩
            · rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hqM, (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub hq))).2⟩)
            (by rw [card_pair hpq, h2_0 M hMa])).symm
          have hrIn : r ∈ ({p, q} : Finset P) := hM_eq ▸ hEqM ▸ mem_sdiff.2 ⟨hrM', (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub hr))).2⟩
          rcases mem_insert.1 hrIn with h | h; exact hpr h.symm; exact hqr (mem_singleton.1 h).symm
      -- Probeer eerst {{y1, y2}, {y3, w}}; als één van beide in a0 zit, werkt {{y1, y3}, {y2, w}}!
      rcases hS_pair_or y1 hy1S y2 (mem_inter.1 hy2S).2 hy12 with h12O | h12A
      · rcases hS_pair_or y3 hy3S w hwR hy3w with h3wO | h3wA
        · exact hcov_all {y1, y2} {y3, w} h12O h3wO (hdisj_pm y1 y2 y3 w hy13 hy1w hy23 hy2w) (fun z hz => by
            rw [hrem4_eq] at hz
            rcases mem_insert.1 hz with rfl | hz; · exact Or.inl (mem_insert_self _ _)
            rcases mem_insert.1 hz with rfl | hz; · exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
            rcases mem_insert.1 hz with rfl | hz; · exact Or.inr (mem_insert_self _ _)
            · rw [mem_singleton.1 hz]; exact Or.inr (mem_insert_of_mem (mem_singleton_self _)))
        · -- {y3, w} ∈ a0 → zowel {y3, y1} (adjacent aan {y3, w}) als {y2, w} (disjunct van {y3, y1}? nee, gebruik {y1, w} + {y2, y3}!)
          -- Wait: {y3, w} ∈ a0 ⇒ {y3, y2} ∈ OutRem4 (adj) EN {y1, w} ∈ OutRem4? Check! {y1, w} snijdt {y3, w} in w!
          -- Beter: {y1, y3} ∈ OutRem4 (want {y3, y1} adj aan {y3, w}) EN {y2, w}: is {y2, w} disjunct van {y3, w}? Nee!
          -- {y2, w} en {y3, w} delen w, dus als {y2, w} ∈ a0 dan zelfde lijn M → y2 ∈ {y3, w}, onmogelijk!
          have h31O : ({y3, y1} : Line) ∈ OutRem4 := hnot_same_adj y3 hy3S w hwR hy3w y1 (mem_inter.1 hy1S).2 hy13.symm hy1w.symm h3wA
          have h2wO : ({y2, w} : Line) ∈ OutRem4 := by
            rcases hS_pair_or y2 hy2S w hwR hy2w with hO | ⟨M', hM'a, hy2M', hwM'⟩
            · exact hO
            · exfalso; obtain ⟨M, hMa, hy3M, hwM⟩ := h3wA
              have hEqM : M' = M := by
                by_contra hne; exact disjoint_left.1 (hdisj_0 M' hM'a M hMa hne)
                  (mem_sdiff.2 ⟨hwM', (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub hwR))).2⟩)
                  (mem_sdiff.2 ⟨hwM, (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub hwR))).2⟩)
              have hM_eq : M \ L = {y3, w} := (eq_of_subset_of_card_le (fun z hz => by
                rcases mem_insert.1 hz with rfl | hz
                · exact mem_sdiff.2 ⟨hy3M, (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub (mem_inter.1 hy3S).2))).2⟩
                · rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hwM, (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub hwR))).2⟩)
                (by rw [card_pair hy3w, h2_0 M hMa])).symm
              have hy2In : y2 ∈ ({y3, w} : Finset P) := hM_eq ▸ hEqM ▸ mem_sdiff.2 ⟨hy2M', (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub (mem_inter.1 hy2S).2))).2⟩
              rcases mem_insert.1 hy2In with h | h; exact hy23 h; exact hy2w (mem_singleton.1 h)
          exact hcov_all {y3, y1} {y2, w} h31O h2wO (hdisj_pm y3 y1 y2 w hy23.symm hy3w hy12 hy1w) (fun z hz => by
            rw [hrem4_eq] at hz
            rcases mem_insert.1 hz with rfl | hz; · exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
            rcases mem_insert.1 hz with rfl | hz; · exact Or.inr (mem_insert_self _ _)
            rcases mem_insert.1 hz with rfl | hz; · exact Or.inl (mem_insert_self _ _)
            · rw [mem_singleton.1 hz]; exact Or.inr (mem_insert_of_mem (mem_singleton_self _)))
      · -- {y1, y2} ∈ a0 → {y1, y3} ∈ OutRem4 (adj) en {y2, w} ∈ OutRem4 (adj aan {y2, y1})!
        have h13O : ({y1, y3} : Line) ∈ OutRem4 := hnot_same_adj y1 hy1S y2 (mem_inter.1 hy2S).2 hy12 y3 (mem_inter.1 hy3S).2 hy13 hy23 h12A
        have h2wO : ({y2, w} : Line) ∈ OutRem4 := by
          obtain ⟨M, hMa, hy1M, hy2M⟩ := h12A
          exact hnot_same_adj y2 hy2S y1 (mem_inter.1 hy1S).2 hy12.symm w hwR hy2w hy1w ⟨M, hMa, hy2M, hy1M⟩
        exact hcov_all {y1, y3} {y2, w} h13O h2wO (hdisj_pm y1 y3 y2 w hy12 hy1w hy23.symm hy3w) (fun z hz => by
          rw [hrem4_eq] at hz
          rcases mem_insert.1 hz with rfl | hz; · exact Or.inl (mem_insert_self _ _)
          rcases mem_insert.1 hz with rfl | hz; · exact Or.inr (mem_insert_self _ _)
          rcases mem_insert.1 hz with rfl | hz; · exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
          · rw [mem_singleton.1 hz]; exact Or.inr (mem_insert_of_mem (mem_singleton_self _)))
  obtain ⟨M0, hM0_sub, hM0_pd, hM0_pi, hM0_max⟩ := hex_M0
  have hM0_out : M0 ⊆ Out F L := hM0_sub.trans (filter_subset _ _)
  have hM0_HY : M0 ⊆ HY := fun M hM => hOutRem4_HY M (hM0_sub hM)
  -- 5. Algemene bouwer voor een geldige keuze van (Cg, cpLine : P → Line, cOf : P → P):
  let eR3 := R3.equivFin
  let e4 : Fin 4 ≃ rem4 := (rem4.equivFin.trans (finCongr hrem4_4)).symm
  let cOf (a : P) : P := if h : a ∈ R3 then (e4 (Fin.castLE hR3_le4 (eR3 ⟨a, h⟩))).val else xStar
  have hcOf_mem : ∀ a ∈ R3, cOf a ∈ rem4 := fun a ha => by
    simp only [cOf, dite_eq_left ha]; exact (e4 _).property
  have hcOf_inj : ∀ a ∈ R3, ∀ b ∈ R3, cOf a = cOf b → a = b := fun a ha b hb hEq => by
    simp only [cOf, dite_eq_left ha, dite_eq_left hb] at hEq
    exact congrArg Subtype.val (eR3.injective (Fin.castLE_injective _ (e4.injective (Subtype.ext hEq))))
  let colOf (y : P) : Fin 13 :=
    if h : y ∈ rem4 then ⟨(e4.symm ⟨y, h⟩).val + 1, by omega⟩ else 11
  have hcolOf_range : ∀ y ∈ rem4, 1 ≤ (colOf y).val ∧ (colOf y).val ≤ 4 := fun y hy => by
    simp only [colOf, dite_eq_left hy]; have := (e4.symm ⟨y, hy⟩).isLt; omega
  have hcolOf_inj : ∀ y1 ∈ rem4, ∀ y2 ∈ rem4, colOf y1 = colOf y2 → y1 = y2 := fun y1 h1 y2 h2 hEq => by
    simp only [colOf, dite_eq_left h1, dite_eq_left h2] at hEq
    have hv : e4.symm ⟨y1, h1⟩ = e4.symm ⟨y2, h2⟩ := by apply Fin.ext; have := Fin.ext_iff.1 hEq; dsimp at this; omega
    exact congrArg Subtype.val (e4.symm.injective hv)
  -- Kernbouwer gegeven Cg en een kopielijn cpLine a ∈ thru (Anc) a (met cOf a ∉ cpLine a, cpLine a ∉ Cg) voor elk a ∈ R3!
  have build_2b :
      ∀ (Cg : Finset Line), Cg ⊆ HY \ M0 →
        (∀ A ∈ Cg, ∀ B ∈ Cg, A ≠ B → Disjoint A B) →
      ∀ (cpLine : P → Line),
        (∀ a ∈ R3, cpLine a ∈ thru (Anc F L) a ∧ cOf a ∉ cpLine a ∧ cpLine a ∉ Cg) →
        (u F L > 0 → ∀ x ∈ D6 F L, (∃ M ∈ M0, x ∈ M) ∨ (∃ N ∈ Cg, x ∈ N)) →
        (u F L > 0 → u F L ≤ ((univ \ L).filter (fun x =>
          (∀ N ∈ Cg, x ∉ N) ∧ (x ∈ D6 F L → ∃ M ∈ M0, x ∈ M))).card) →
        EFL13Completion.Colorable F := by
    intro Cg hCg_sub hCg_pd cpLine hcp hD6_cov hGpm_card
    let Ccp : Finset Line := R3.image cpLine
    have hcp_inj : ∀ a ∈ R3, ∀ b ∈ R3, cpLine a = cpLine b → a = b := fun a ha b hb hEq => by
      by_contra hne
      have hMa := (hcp a ha).1; have hMb := (hcp b hb).1
      exact (mem_filter.1 (mem_thru.1 hMa).1).2.1
        (g.eq (mem_filter.1 (mem_thru.1 hMa).1).1 hL hne (mem_thru.1 hMa).2 (hEq ▸ (mem_thru.1 hMb).2)
          (mem_filter.1 ha).1 (mem_filter.1 hb).1)
    have hCcp_disj_M0 : Disjoint Ccp M0 := disjoint_left.2 fun M hM1 hM2 => by
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hM1
      exact disjoint_left.1 anc_disjoint_out (mem_thru.1 (hcp a ha).1).1 (hM0_out hM2)
    have hCcp_disj_Cg : Disjoint Ccp Cg := disjoint_left.2 fun M hM1 hM2 => by
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hM1; exact (hcp a ha).2.2 hM2
    let Hrem : Finset Line := HY \ (M0 ∪ Ccp ∪ Cg)
    have hHrem_r2 : ∀ a ∈ L, (Hrem.filter (fun M => a ∈ M)).card ≤ 2 := by
      intro a haL
      by_cases haR3 : a ∈ R3
      · have hcp_in : cpLine a ∈ thru (Anc F L) a := (hcp a haR3).1
        have hsub : Hrem.filter (fun M => a ∈ M) ⊆ (thru (Anc F L) a).erase (cpLine a) := by
          intro M hM; obtain ⟨hMrem, haM⟩ := mem_filter.1 hM
          obtain ⟨hMHY, hMnot⟩ := mem_sdiff.1 hMrem
          have hMA : M ∈ Anc F L := by
            rcases hp_cases (mem_filter.1 hMHY).1 with h | hA | hO
            · exact absurd h (mem_filter.1 hMHY).2.1
            · exact hA
            · exact absurd haL (disjoint_left.1 (mem_filter.1 hO).2 haM)
          refine mem_erase.2 ⟨fun h => hMnot (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨a, haR3, h.symm⟩))),
            mem_thru.2 ⟨hMA, haM⟩⟩
        have hra3 := (mem_filter.1 haR3).2; unfold r at hra3
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hcp_in, hra3])
      · have hsub : Hrem.filter (fun M => a ∈ M) ⊆ thru (Anc F L) a := by
          intro M hM; obtain ⟨hMrem, haM⟩ := mem_filter.1 hM
          have hMHY := (mem_sdiff.1 hMrem).1
          have hMA : M ∈ Anc F L := by
            rcases hp_cases (mem_filter.1 hMHY).1 with h | hA | hO
            · exact absurd h (mem_filter.1 hMHY).2.1
            · exact hA
            · exact absurd haL (disjoint_left.1 (mem_filter.1 hO).2 haM)
          exact mem_thru.2 ⟨hMA, haM⟩
        have hle2 : r F L a ≤ 2 := by have := hr_le3 a haL; have : r F L a ≠ 3 := fun h => haR3 (mem_filter.2 ⟨haL, h⟩); omega
        exact (card_le_card hsub).trans hle2
    obtain ⟨c6, hc6⟩ := hp_sub_r2_six_colorable g hL h6 hxStarX Hrem
      (fun M hM => (mem_filter.1 (mem_sdiff.1 hM).1).1)
      (fun M hM => (mem_filter.1 (mem_sdiff.1 hM).1).2.1)
      (fun M hM => (mem_filter.1 (mem_sdiff.1 hM).1).2.2) hHrem_r2
    -- Definieer c0 op Hp F L:
    --   0: L, T*, M0
    --   1..4: {x*, y} (colOf y) en cpLine a (colOf (cOf a))
    --   5..10: Hrem (c6 M + 5)
    --   12: Cg
    let c0 : Line → Fin 13 := fun M =>
      if M = L ∨ M = Tstar ∨ M ∈ M0 then 0
      else if M ∈ Cg then 12
      else if hcpM : ∃ a ∈ R3, M = cpLine a then colOf (cOf (Classical.choose hcpM))
      else if hyM : ∃ y ∈ rem4, M = {xStar, y} then colOf (Classical.choose hyM)
      else ⟨(c6 M).val + 5, by omega⟩
    have hc_L : c0 L = 0 := by simp [c0]
    have hc_T : c0 Tstar = 0 := by simp [c0]
    have hc_M0 : ∀ M ∈ M0, c0 M = 0 := fun M hM => by simp [c0, hM]
    have hnot_T_HY : ∀ M ∈ HY, M ≠ Tstar := fun M hM h => hHY_not_uv M hM
      ⟨h ▸ mem_insert_of_mem (mem_insert_self _ _), h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩
    have hnot_pair_HY : ∀ M ∈ HY, ∀ y ∈ rem4, M ≠ {xStar, y} := fun M hM y _ h => by
      have hxY : xStar ∈ Y := (mem_filter.1 hM).2.2 (h.symm ▸ mem_sdiff.2 ⟨mem_insert_self _ _, hxStarL⟩)
      exact ne_of_mem_erase hxY rfl
    have hc_Cg : ∀ M ∈ Cg, c0 M = 12 := fun M hM => by
      have hMHY := (mem_sdiff.1 (hCg_sub hM)).1
      have hnotM0 := (mem_sdiff.1 (hCg_sub hM)).2
      simp [c0, (mem_filter.1 hMHY).2.1, hnot_T_HY M hMHY, hnotM0, hM]
    have hc_cp : ∀ a ∈ R3, c0 (cpLine a) = colOf (cOf a) := fun a ha => by
      have hMHY := hAnc_HY _ (mem_thru.1 (hcp a ha).1).1
      have hnotM0 : cpLine a ∉ M0 := fun h => disjoint_left.1 hCcp_disj_M0 (mem_image.2 ⟨a, ha, rfl⟩) h
      have hex : ∃ b ∈ R3, cpLine a = cpLine b := ⟨a, ha, rfl⟩
      simp only [c0, (mem_filter.1 hMHY).2.1, hnot_T_HY _ hMHY, hnotM0, (hcp a ha).2.2, or_self, ite_false, dite_eq_left hex]
      have hEq := hcp_inj _ (Classical.choose_spec hex).1 a ha (Classical.choose_spec hex).2.symm
      rw [hEq]
    have hc_pair : ∀ y ∈ rem4, c0 {xStar, y} = colOf y := fun y hy => by
      have hyx : y ≠ xStar := ne_of_mem_erase (hrem4_sub hy)
      have hneL : ({xStar, y} : Line) ≠ L := fun h => hxStarL (h ▸ mem_insert_self _ _)
      have hneT : ({xStar, y} : Line) ≠ Tstar := fun h => by
        have := congrArg Finset.card h; rw [card_pair hyx.symm, hTstar_card] at this; omega
      have hnotM0 : ({xStar, y} : Line) ∉ M0 := fun h => hnot_pair_HY _ (hM0_HY h) y hy rfl
      have hnotCg : ({xStar, y} : Line) ∉ Cg := fun h => hnot_pair_HY _ (mem_sdiff.1 (hCg_sub h)).1 y hy rfl
      have hnotCp : ¬ (∃ a ∈ R3, ({xStar, y} : Line) = cpLine a) := fun ⟨a, ha, h⟩ =>
        hnot_pair_HY _ (hAnc_HY _ (mem_thru.1 (hcp a ha).1).1) y hy h.symm
      have hex : ∃ z ∈ rem4, ({xStar, y} : Line) = {xStar, z} := ⟨y, hy, rfl⟩
      simp only [c0, hneL, hneT, hnotM0, hnotCg, or_self, ite_false, dite_eq_right hnotCp, dite_eq_left hex]
      have hspec := Classical.choose_spec hex
      have hEq : Classical.choose hex = y := by
        let z := Classical.choose hex
        have hzspec : z ∈ rem4 ∧ ({xStar, y} : Line) = {xStar, z} := Classical.choose_spec hex
        have hm : z ∈ ({xStar, y} : Line) := by rw [hzspec.2]; exact mem_insert_of_mem (mem_singleton_self z)
        rcases mem_insert.1 hm with h | h
        · exact absurd h (ne_of_mem_erase (hrem4_sub hzspec.1))
        · exact mem_singleton.1 h
      rw [hEq]
    have hc_Hrem : ∀ M ∈ Hrem, c0 M = ⟨(c6 M).val + 5, by omega⟩ := fun M hM => by
      obtain ⟨hMHY, hnot⟩ := mem_sdiff.1 hM
      have hnotM0 : M ∉ M0 := fun h => hnot (mem_union_left _ (mem_union_left _ h))
      have hnotCg : M ∉ Cg := fun h => hnot (mem_union_right _ h)
      have hnotCp : ¬ (∃ a ∈ R3, M = cpLine a) := fun ⟨a, ha, h⟩ => hnot (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨a, ha, h.symm⟩)))
      have hnotP : ¬ (∃ y ∈ rem4, M = {xStar, y}) := fun ⟨y, hy, h⟩ => hnot_pair_HY M hMHY y hy h
      simp only [c0, (mem_filter.1 hMHY).2.1, hnot_T_HY M hMHY, hnotM0, hnotCg, or_self, ite_false,
        dite_eq_right hnotCp, dite_eq_right hnotP]
    -- Partitie van Hp F L:
    have hHp_part : ∀ M ∈ Hp F L, M = L ∨ M = Tstar ∨ M ∈ M0 ∨ M ∈ Cg ∨ (∃ a ∈ R3, M = cpLine a) ∨
        (∃ y ∈ rem4, M = {xStar, y}) ∨ M ∈ Hrem := fun M hM => by
      by_cases hML : M = L; · exact Or.inl hML
      by_cases hxM : xStar ∈ M
      · rcases hxStar_hp M hM hxM with rfl | ⟨y, hy, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, rfl⟩)))))
      · have hMHY : M ∈ HY := mem_filter.2 ⟨hM, hML, fun z hz => mem_erase.2 ⟨fun h => hxM (h ▸ (mem_sdiff.1 hz).1),
          mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩⟩⟩
        by_cases hMM0 : M ∈ M0; · exact Or.inr (Or.inr (Or.inl hMM0))
        by_cases hMCg : M ∈ Cg; · exact Or.inr (Or.inr (Or.inr (Or.inl hMCg)))
        by_cases hMCp : M ∈ Ccp
        · obtain ⟨a, ha, rfl⟩ := mem_image.1 hMCp; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_sdiff.2 ⟨hMHY, by simp [hMM0, hMCp, hMCg]⟩))))))
    -- Properness van c0 via de 4 disjuncte kleurklassen {0}, {1..4}, {5..10}, {12}:
    have hproper : ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c0 M ≠ c0 N := by
      have hdisj_T_M0 : ∀ M ∈ M0, Disjoint Tstar M := fun M hM => by
        rw [disjoint_left]; intro z hzT hzM
        have hzR : z ∈ rem4 := (mem_filter.1 (hM0_sub hM)).2 (mem_sdiff.2 ⟨hzM, disjoint_left.1 (mem_filter.1 (hM0_out hM)).2 hzM⟩)
        rcases mem_insert.1 hzT with rfl | hzT
        · exact ne_of_mem_erase (hrem4_sub hzR) rfl
        rcases mem_insert.1 hzT with rfl | hzT
        · exact ne_of_mem_erase (mem_of_mem_erase hzR) rfl
        · exact ne_of_mem_erase hzR (mem_singleton.1 hzT)
      have hdisj_L_M0 : ∀ M ∈ M0, Disjoint L M := fun M hM => (mem_filter.1 (hM0_out hM)).2.symm
      have hdisj_L_T : Disjoint L Tstar := (mem_filter.1 hTstar).2.symm
      have hval_bounds : ∀ M ∈ Hp F L,
          ((M = L ∨ M = Tstar ∨ M ∈ M0) ∧ (c0 M).val = 0) ∨
          (((∃ a ∈ R3, M = cpLine a) ∨ (∃ y ∈ rem4, M = {xStar, y})) ∧ 1 ≤ (c0 M).val ∧ (c0 M).val ≤ 4) ∨
          (M ∈ Hrem ∧ 5 ≤ (c0 M).val ∧ (c0 M).val ≤ 10) ∨
          (M ∈ Cg ∧ (c0 M).val = 12) := fun M hM => by
        rcases hHp_part M hM with rfl | rfl | hMM0 | hMCg | ⟨a, ha, rfl⟩ | ⟨y, hy, rfl⟩ | hMrem
        · exact Or.inl ⟨Or.inl rfl, by rw [hc_L]; rfl⟩
        · exact Or.inl ⟨Or.inr (Or.inl rfl), by rw [hc_T]; rfl⟩
        · exact Or.inl ⟨Or.inr (Or.inr hMM0), by rw [hc_M0 M hMM0]; rfl⟩
        · exact Or.inr (Or.inr (Or.inr ⟨hMCg, by rw [hc_Cg M hMCg]; rfl⟩))
        · exact Or.inr (Or.inl ⟨Or.inl ⟨a, ha, rfl⟩, by rw [hc_cp a ha]; exact hcolOf_range _ (hcOf_mem a ha)⟩)
        · exact Or.inr (Or.inl ⟨Or.inr ⟨y, hy, rfl⟩, by rw [hc_pair y hy]; exact hcolOf_range y hy⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hMrem, by rw [hc_Hrem M hMrem]; dsimp; have := (c6 M).isLt; omega⟩))
      intro M hM N hN hne hnd hEq
      have hvalEq : (c0 M).val = (c0 N).val := congrArg Fin.val hEq
      rcases hval_bounds M hM with ⟨hM0, hMv⟩ | ⟨hM1, hMv1, hMv4⟩ | ⟨hM2, hMv5, hMv10⟩ | ⟨hM3, hMv⟩ <;>
        rcases hval_bounds N hN with ⟨hN0, hNv⟩ | ⟨hN1, hNv1, hNv4⟩ | ⟨hN2, hNv5, hNv10⟩ | ⟨hN3, hNv⟩
      · rcases hM0 with rfl | rfl | hMM0 <;> rcases hN0 with rfl | rfl | hNM0
        · exact hne rfl
        · exact hnd hdisj_L_T
        · exact hnd (hdisj_L_M0 N hNM0)
        · exact hnd hdisj_L_T.symm
        · exact hne rfl
        · exact hnd (hdisj_T_M0 N hNM0)
        · exact hnd (hdisj_L_M0 M hMM0).symm
        · exact hnd (hdisj_T_M0 M hMM0).symm
        · exact hnd (hM0_pd M hMM0 N hNM0 hne)
      · omega
      · omega
      · omega
      · omega
      · rcases hM1 with ⟨am, ham, rfl⟩ | ⟨ym, hym, rfl⟩ <;> rcases hN1 with ⟨an, han, rfl⟩ | ⟨yn, hyn, rfl⟩
        · rw [hc_cp am ham, hc_cp an han] at hEq
          exact hne (congrArg cpLine (hcOf_inj am ham an han (hcolOf_inj _ (hcOf_mem am ham) _ (hcOf_mem an han) hEq)))
        · rw [hc_cp am ham, hc_pair yn hyn] at hEq
          have hcEq : cOf am = yn := hcolOf_inj _ (hcOf_mem am ham) yn hyn hEq
          obtain ⟨p, hpM, hpN⟩ := not_disjoint_iff.1 hnd
          rcases mem_insert.1 hpN with rfl | h
          · exact hxStar_not_anc _ (mem_thru.1 (hcp am ham).1).1 hpM
          · exact (hcp am ham).2.1 (hcEq ▸ (mem_singleton.1 h) ▸ hpM)
        · rw [hc_pair ym hym, hc_cp an han] at hEq
          have hcEq : ym = cOf an := hcolOf_inj ym hym _ (hcOf_mem an han) hEq
          obtain ⟨p, hpM, hpN⟩ := not_disjoint_iff.1 hnd
          rcases mem_insert.1 hpM with rfl | h
          · exact hxStar_not_anc _ (mem_thru.1 (hcp an han).1).1 hpN
          · exact (hcp an han).2.1 (hcEq ▸ (mem_singleton.1 h) ▸ hpN)
        · rw [hc_pair ym hym, hc_pair yn hyn] at hEq
          exact hne (congrArg (fun z => ({xStar, z} : Line)) (hcolOf_inj ym hym yn hyn hEq))
      · omega
      · omega
      · omega
      · omega
      · rw [hc_Hrem M hM2, hc_Hrem N hN2] at hEq
        have h6Eq : c6 M = c6 N := Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
        exact hc6 M hM2 N hN2 hne hnd h6Eq
      · omega
      · omega
      · omega
      · omega
      · exact hnd (hCg_pd M hM3 N hN3 hne)
    -- Kleur 12 zit uitsluitend op Cg:
    have h12_iff : ∀ M ∈ Hp F L, c0 M = 12 → M ∈ Cg := fun M hM h12 => by
      rcases hHp_part M hM with rfl | rfl | hMM0 | hMCg | ⟨a, ha, rfl⟩ | ⟨y, hy, rfl⟩ | hMrem
      · rw [hc_L] at h12; simp at h12
      · rw [hc_T] at h12; simp at h12
      · rw [hc_M0 M hMM0] at h12; simp at h12
      · exact hMCg
      · rw [hc_cp a ha] at h12; have := (hcolOf_range _ (hcOf_mem a ha)).2; rw [h12] at this; simp at this
      · rw [hc_pair y hy] at h12; have := (hcolOf_range y hy).2; rw [h12] at this; simp at this
      · rw [hc_Hrem M hMrem] at h12; have := congrArg Fin.val h12; dsimp at this; have := (c6 M).isLt; omega
    -- Bouw pm voor Unused F L:
    have hex_pm : ∃ pm : P → P,
        (∀ a ∈ Unused F L, pm a ∉ L) ∧
        (∀ a ∈ Unused F L, ∀ b ∈ Unused F L, pm a = pm b → a = b) ∧
        (∀ a ∈ Unused F L, (12 : Fin 13) ∉ cols F L c0 (pm a)) ∧
        (∀ a ∈ Unused F L, (thru (Anc F L) (pm a)).card + o F L (pm a) = 6 → (0 : Fin 13) ∈ cols F L c0 (pm a)) := by
      by_cases hu0 : u F L = 0
      · have hUe := unused_eq_empty_of_u0 h6 hu0
        exact ⟨id, by simp [hUe], by simp [hUe], by simp [hUe], by simp [hUe]⟩
      · let Gpm := (univ \ L).filter (fun x => (∀ N ∈ Cg, x ∉ N) ∧ (x ∈ D6 F L → ∃ M ∈ M0, x ∈ M))
        refine exists_pm_of_good_set h6 c0 12 Gpm (filter_subset _ _) (hGpm_card (by omega)) ?_ ?_
        · intro x hx h12; obtain ⟨M, hM, hMc⟩ := mem_image.1 h12
          exact (mem_filter.1 hx).2.1 M (h12_iff M (mem_thru.1 hM).1 hMc) (mem_thru.1 hM).2
        · intro x hx hd6
          obtain ⟨M, hMM0, hxM⟩ := (mem_filter.1 hx).2.2 (mem_filter.2 ⟨(mem_filter.1 hx).1, hd6⟩)
          exact mem_image.2 ⟨M, mem_thru.2 ⟨out_subset_hp g (hM0_out hMM0), hxM⟩, hc_M0 M hMM0⟩
    obtain ⟨pm, hpmX, hpminj, hG1, hG2⟩ := hex_pm
    refine colorable_of_assemble6 g hL h6 c0 hc_L hproper 12 (by decide) pm hpmX hpminj hG1 hG2 ?_ ?_
    · -- G3:
      intro hUne x hxL hd6
      have hu_pos : 0 < u F L := by rw [← unused_card_eq_u h6]; exact card_pos.2 hUne
      rcases hD6_cov hu_pos x (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hxL⟩, hd6⟩) with ⟨M, hMM0, hxM⟩ | ⟨N, hNCg, hxN⟩
      · left; exact mem_image.2 ⟨M, mem_thru.2 ⟨out_subset_hp g (hM0_out hMM0), hxM⟩, hc_M0 M hMM0⟩
      · right; exact mem_image.2 ⟨N, mem_thru.2 ⟨(mem_filter.1 (mem_sdiff.1 (hCg_sub hNCg)).1).1, hxN⟩, hc_Cg N hNCg⟩
    · -- C1:
      intro a haL hra1 x hxL haxF
      have h0a : (0 : Fin 13) ∈ cols F L c0 a :=
        mem_image.2 ⟨L, mem_thru.2 ⟨mem_filter.2 ⟨hL, Or.inl rfl⟩, haL⟩, hc_L⟩
      by_cases hxx : x = xStar
      · rw [hxx]
        have h0x : (0 : Fin 13) ∈ cols F L c0 xStar :=
          mem_image.2 ⟨Tstar, mem_thru.2 ⟨hTstar_Hp, mem_insert_self _ _⟩, hc_T⟩
        have h0in : (0 : Fin 13) ∈ cols F L c0 a ∩ cols F L c0 xStar := mem_inter.2 ⟨h0a, h0x⟩
        by_cases haR3 : a ∈ R3
        · have hca : colOf (cOf a) ∈ cols F L c0 a :=
            mem_image.2 ⟨cpLine a, mem_thru.2 ⟨(mem_filter.1 (hAnc_HY _ (mem_thru.1 (hcp a haR3).1).1)).1,
              (mem_thru.1 (hcp a haR3).1).2⟩, hc_cp a haR3⟩
          have hcx : colOf (cOf a) ∈ cols F L c0 xStar :=
            mem_image.2 ⟨{xStar, cOf a}, mem_thru.2 ⟨out_subset_hp g (hxStar_pair _ (hcOf_mem a haR3)), mem_insert_self _ _⟩,
              hc_pair _ (hcOf_mem a haR3)⟩
          have hne0 : colOf (cOf a) ≠ 0 := by have := (hcolOf_range _ (hcOf_mem a haR3)).1; intro h; rw [h] at this; simp at this
          have h2 : 2 ≤ (cols F L c0 a ∩ cols F L c0 xStar).card := by
            rw [← card_pair hne0.symm]; apply card_le_card; intro z hz
            rcases mem_insert.1 hz with rfl | hz
            · exact h0in
            · rw [mem_singleton.1 hz]; exact mem_inter.2 ⟨hca, hcx⟩
          have := (mem_filter.1 haR3).2; omega
        · have hra_le2 : r F L a ≤ 2 := by have := hr_le3 a haL; have : r F L a ≠ 3 := fun h => haR3 (mem_filter.2 ⟨haL, h⟩); omega
          have h1 : 1 ≤ (cols F L c0 a ∩ cols F L c0 xStar).card := card_pos.2 ⟨0, h0in⟩; omega
      · -- x ∈ Y: a ∉ R3 (want elk R3-anker dekt heel Y!), dus r(a) ≤ 2, o(x) ≤ 5!
        have hxY : x ∈ Y := mem_erase.2 ⟨hxx, mem_sdiff.2 ⟨mem_univ _, hxL⟩⟩
        have hra_le2 : r F L a ≤ 2 := by
          by_contra hgt; have haR3 : a ∈ R3 := mem_filter.2 ⟨haL, by have := hr_le3 a haL; omega⟩
          obtain ⟨hEqY, _, _⟩ := hR3_part a haR3
          obtain ⟨M, hMa, hxM⟩ := mem_biUnion.1 (hEqY.symm ▸ hxY)
          exact not_pair g (mem_thru.1 hMa).1 haL hxL (mem_thru.1 hMa).2 (mem_sdiff.1 hxM).1 haxF
        have ho_le5 : o F L x ≤ 5 := by
          have hb := outside_budget g hxL; rw [card_outside_seven h6] at hb
          have hne6 : o F L x ≠ 6 := fun h => by have : 0 < (S6 F L).card := card_pos.2 ⟨x, mem_s6.2 ⟨hxL, h⟩⟩; omega
          omega
        by_cases hsum6 : r F L a + o F L x ≤ 6
        · omega
        · have hra2 : r F L a = 2 := by omega
          have ho5x : o F L x = 5 := by omega
          have h0x : (0 : Fin 13) ∈ cols F L c0 x := by
            by_cases hxu' : x = u0
            · exact mem_image.2 ⟨Tstar, mem_thru.2 ⟨hTstar_Hp, hxu' ▸ mem_insert_of_mem (mem_insert_self _ _)⟩, hc_T⟩
            by_cases hxv' : x = v0
            · exact mem_image.2 ⟨Tstar, mem_thru.2 ⟨hTstar_Hp, hxv' ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩, hc_T⟩
            · have hxR : x ∈ rem4 := mem_erase.2 ⟨hxv', mem_erase.2 ⟨hxu', hxY⟩⟩
              have hnc : ¬ covered F L a x := fun ⟨N, hNA, haN, hxN⟩ => not_pair g hNA haL hxL haN hxN haxF
              have hdem : (a, x) ∈ demand F L :=
                mem_filter.2 ⟨mem_product.2 ⟨haL, mem_sdiff.2 ⟨mem_univ _, hxL⟩⟩, show 0 < r F L a by omega, hnc⟩
              have hxPi : x ∈ (Pi F L) ∩ rem4 :=
                mem_inter.2 ⟨mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hxL⟩, a, haL, hdem, by unfold need; omega⟩, hxR⟩
              obtain ⟨M, hMM0, hxM⟩ := hM0_pi x hxPi
              exact mem_image.2 ⟨M, mem_thru.2 ⟨out_subset_hp g (hM0_out hMM0), hxM⟩, hc_M0 M hMM0⟩
          have h1 : 1 ≤ (cols F L c0 a ∩ cols F L c0 x).card := card_pos.2 ⟨0, mem_inter.2 ⟨h0a, h0x⟩⟩; omega
  -- 6. Helper: voor elk a ∈ R3 en elke ankerdisjuncte Cg bestaat een kopielijn cpLine a ∈ thru (Anc) a die cOf a én Cg mijdt!
  have hex_cp_avoid : ∀ Cg : Finset Line, (∀ A ∈ Cg, ∀ B ∈ Cg, A ≠ B → Disjoint A B) →
      ∃ cpLine : P → Line, ∀ a ∈ R3, cpLine a ∈ thru (Anc F L) a ∧ cOf a ∉ cpLine a ∧ cpLine a ∉ Cg := by
    intro Cg hCg_pd
    have hper : ∀ a ∈ R3, ∃ M ∈ thru (Anc F L) a, cOf a ∉ M ∧ M ∉ Cg := fun a ha => by
      obtain ⟨hEqY, _, hdisj⟩ := hR3_part a ha
      obtain ⟨Mc, hMca, hcM⟩ := mem_biUnion.1 (hEqY.symm ▸ hrem4_sub (hcOf_mem a ha))
      -- De andere 2 lijnen van a mijden cOf a! En Cg bevat hoogstens 1 lijn van a (want Cg is ankerdisjunct)!
      have h2_other : ((thru (Anc F L) a).erase Mc).card = 2 := by
        rw [card_erase_of_mem hMca]; have := (mem_filter.1 ha).2; unfold r at this; omega
      obtain ⟨M1, M2, hM12, hEq2⟩ := card_eq_two.1 h2_other
      have hM1a : M1 ∈ thru (Anc F L) a := mem_of_mem_erase (hEq2 ▸ mem_insert_self _ _)
      have hM2a : M2 ∈ thru (Anc F L) a := mem_of_mem_erase (hEq2 ▸ mem_insert_of_mem (mem_singleton_self _))
      have hcNot1 : cOf a ∉ M1 := fun h => disjoint_left.1 (hdisj M1 hM1a Mc hMca (ne_of_mem_erase (hEq2 ▸ mem_insert_self _ _)))
        (mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub (hcOf_mem a ha)))).2⟩) hcM
      have hcNot2 : cOf a ∉ M2 := fun h => disjoint_left.1 (hdisj M2 hM2a Mc hMca (ne_of_mem_erase (hEq2 ▸ mem_insert_of_mem (mem_singleton_self _))))
        (mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub (hcOf_mem a ha)))).2⟩) hcM
      by_cases h1Cg : M1 ∈ Cg
      · refine ⟨M2, hM2a, hcNot2, fun h2Cg => disjoint_left.1 (hCg_pd M1 h1Cg M2 h2Cg hM12) (mem_thru.1 hM1a).2 (mem_thru.1 hM2a).2⟩
      · exact ⟨M1, hM1a, hcNot1, h1Cg⟩
    exact ⟨fun a => if h : a ∈ R3 then Classical.choose (hper a h) else ∅,
      fun a ha => by simp only [dite_eq_left ha]; exact Classical.choose_spec (hper a ha)⟩
  -- 7. Kies Cg op basis van remD6 := D6 \ cov(M0) (grootte ∈ {0, 1, 2, 4} want M0 dekt paren van rem4 en |D6| ≠ 3)!
  let remD6 : Finset P := (D6 F L).filter (fun x => ∀ M ∈ M0, x ∉ M)
  -- Helper: elk M ∈ M0 dekt 0 of 2 punten van D6 (of: als z ∈ remD6, heeft z deg 5 in HY en geen lijn in M0!):
  have hrem_le4 : remD6.card ≤ 4 := (card_le_card (filter_subset _ _)).trans hD6_le4
  -- Geval 0: u = 0 of remD6 = ∅ → Cg = ∅!
  by_cases hdone0 : u F L = 0 ∨ remD6.card = 0
  · obtain ⟨cpLine, hcp⟩ := hex_cp_avoid ∅ (by simp)
    refine build_2b ∅ (empty_subset _) (by simp) cpLine hcp ?_ ?_
    · intro hu_pos x hxD
      have h0 : remD6.card = 0 := hdone0.resolve_left (by omega)
      by_contra hno; push Not at hno
      exact notMem_empty x ((card_eq_zero.1 h0) ▸ mem_filter.2 ⟨hxD, hno.1⟩)
    · intro hu_pos
      have h0 : remD6.card = 0 := hdone0.resolve_left (by omega)
      have hEq : (univ \ L).filter (fun x => (∀ N ∈ (∅ : Finset Line), x ∉ N) ∧ (x ∈ D6 F L → ∃ M ∈ M0, x ∈ M)) = univ \ L := by
        ext x; simp only [mem_filter, notMem_empty, IsEmpty.forall_iff, implies_true, true_and, and_iff_left_iff_imp]
        intro _ hxD; by_contra hno; push Not at hno
        exact notMem_empty x ((card_eq_zero.1 h0) ▸ mem_filter.2 ⟨hxD, hno⟩)
      rw [hEq, card_outside_seven h6]; omega
  push Not at hdone0
  -- Geval 1: |remD6| = 1 ({z}) → kies 1 willekeurige lijn e door z in HY (z ∉ cov(M0) ⇒ e ∉ M0), Cg = {e}, 5 vrije pm-punten!
  by_cases hrem1 : remD6.card = 1
  · obtain ⟨z, hzEq⟩ := card_eq_one.1 hrem1
    have hzD : z ∈ D6 F L := (mem_filter.1 (hzEq ▸ mem_singleton_self z)).1
    have hzNotM0 : ∀ M ∈ M0, z ∉ M := (mem_filter.1 (hzEq ▸ mem_singleton_self z)).2
    have hzR : z ∈ rem4 := hD6_sub hzD
    obtain ⟨eg, hegH, hegNe, hegEq⟩ := d6_pair_line g h6 hzD hu0L (ne_of_mem_erase (mem_of_mem_erase hzR))
    have hegHY : eg ∈ HY := mem_filter.2 ⟨hegH, hegNe, by
      rw [hegEq]; intro p hp; rcases mem_insert.1 hp with rfl | hp; exact hrem4_sub hzR; rw [mem_singleton.1 hp]; exact hu0Y⟩
    have hegNotM0 : eg ∉ M0 := fun h => hzNotM0 eg h (mem_sdiff.1 (hegEq.symm ▸ mem_insert_self _ _)).1
    obtain ⟨cpLine, hcp⟩ := hex_cp_avoid {eg} (fun A hA B hB hne => absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne)
    refine build_2b {eg} (singleton_subset_iff.2 (mem_sdiff.2 ⟨hegHY, hegNotM0⟩))
      (fun A hA B hB hne => absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne) cpLine hcp ?_ ?_
    · intro _ x hxD
      by_cases hxM : ∃ M ∈ M0, x ∈ M
      · exact Or.inl hxM
      · right; push Not at hxM
        have hxz : x = z := mem_singleton.1 (hzEq ▸ mem_filter.2 ⟨hxD, hxM⟩)
        exact ⟨eg, mem_singleton_self _, hxz ▸ (mem_sdiff.1 (hegEq.symm ▸ mem_insert_self _ _)).1⟩
    · intro _
      -- Alle 5 punten (univ \ L) \ {z, u0} mijden eg en liggen in het goede filter!
      have hsub : (univ \ L) \ {z, u0} ⊆ (univ \ L).filter (fun x =>
          (∀ N ∈ ({eg} : Finset Line), x ∉ N) ∧ (x ∈ D6 F L → ∃ M ∈ M0, x ∈ M)) := by
        intro x hx; obtain ⟨hxX, hxnot⟩ := mem_sdiff.1 hx
        refine mem_filter.2 ⟨hxX, ?_, ?_⟩
        · intro N hN hxN; rw [mem_singleton.1 hN] at hxN
          exact hxnot (hegEq ▸ mem_sdiff.2 ⟨hxN, (mem_sdiff.1 hxX).2⟩)
        · intro hxD; by_contra hno; push Not at hno
          have hxz : x = z := mem_singleton.1 (hzEq ▸ mem_filter.2 ⟨hxD, hno⟩)
          exact hxnot (hxz ▸ mem_insert_self _ _)
      have h5 : ((univ \ L) \ {z, u0}).card = 5 := by
        rw [card_sdiff_of_subset (fun p hp => by rcases mem_insert.1 hp with rfl | hp; exact mem_of_mem_erase (hrem4_sub hzR); rw [mem_singleton.1 hp]; exact mem_of_mem_erase hu0Y),
          card_outside_seven h6, card_pair (ne_of_mem_erase (mem_of_mem_erase hzR))]
      exact hu_le5.trans (h5 ▸ card_le_card hsub)
  -- Geval 2: |remD6| = 2 ({z1, z2}) → Cg = {lijn door z1, z2} (mijdt M0, verwijdert 0 punten van good → 5 vrije pm-punten!)
  by_cases hrem2 : remD6.card = 2
  · obtain ⟨z1, z2, hz12, hzEq⟩ := card_eq_two.1 hrem2
    have hz1D := (mem_filter.1 (hzEq ▸ mem_insert_self _ _)).1
    have hz2D := (mem_filter.1 (hzEq ▸ mem_insert_of_mem (mem_singleton_self _))).1
    have hz1NotM0 := (mem_filter.1 (hzEq ▸ mem_insert_self _ _)).2
    have hz1R := hD6_sub hz1D; have hz2R := hD6_sub hz2D
    obtain ⟨e12, he12H, he12Ne, he12Eq⟩ := d6_pair_line g h6 hz1D (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub hz2R))).2 hz12
    have he12HY : e12 ∈ HY := mem_filter.2 ⟨he12H, he12Ne, by
      rw [he12Eq]; intro p hp; rcases mem_insert.1 hp with rfl | hp; exact hrem4_sub hz1R; rw [mem_singleton.1 hp]; exact hrem4_sub hz2R⟩
    have he12NotM0 : e12 ∉ M0 := fun h => hz1NotM0 e12 h (mem_sdiff.1 (he12Eq.symm ▸ mem_insert_self _ _)).1
    obtain ⟨cpLine, hcp⟩ := hex_cp_avoid {e12} (fun A hA B hB hne => absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne)
    refine build_2b {e12} (singleton_subset_iff.2 (mem_sdiff.2 ⟨he12HY, he12NotM0⟩))
      (fun A hA B hB hne => absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne) cpLine hcp ?_ ?_
    · intro _ x hxD
      by_cases hxM : ∃ M ∈ M0, x ∈ M
      · exact Or.inl hxM
      · right; push Not at hxM
        have hx12 : x ∈ ({z1, z2} : Finset P) := hzEq ▸ mem_filter.2 ⟨hxD, hxM⟩
        rcases mem_insert.1 hx12 with rfl | h
        · exact ⟨e12, mem_singleton_self _, (mem_sdiff.1 (he12Eq.symm ▸ mem_insert_self _ _)).1⟩
        · exact ⟨e12, mem_singleton_self _, (mem_singleton.1 h) ▸ (mem_sdiff.1 (he12Eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
    · intro _
      have hsub : (univ \ L) \ {z1, z2} ⊆ (univ \ L).filter (fun x =>
          (∀ N ∈ ({e12} : Finset Line), x ∉ N) ∧ (x ∈ D6 F L → ∃ M ∈ M0, x ∈ M)) := by
        intro x hx; obtain ⟨hxX, hxnot⟩ := mem_sdiff.1 hx
        refine mem_filter.2 ⟨hxX, ?_, ?_⟩
        · intro N hN hxN; rw [mem_singleton.1 hN] at hxN
          exact hxnot (he12Eq ▸ mem_sdiff.2 ⟨hxN, (mem_sdiff.1 hxX).2⟩)
        · intro hxD; by_contra hno; push Not at hno
          exact hxnot (hzEq ▸ mem_filter.2 ⟨hxD, hno⟩)
      have h5 : ((univ \ L) \ {z1, z2}).card = 5 := by
        rw [card_sdiff_of_subset (fun p hp => by rcases mem_insert.1 hp with rfl | hp; exact mem_of_mem_erase (hrem4_sub hz1R); rw [mem_singleton.1 hp]; exact mem_of_mem_erase (hrem4_sub hz2R)),
          card_outside_seven h6, card_pair hz12]
      exact hu_le5.trans (h5 ▸ card_le_card hsub)
  -- Geval 3: |remD6| ≥ 3 → moet |D6| = 4 en M0 = ∅ zijn (want als M0 ≠ ∅, dekt M0 ≥ 2 punten van rem4 = D6 → |remD6| ≤ 2)!
  · have hD6_4 : (D6 F L).card = 4 := by
      have hge3 : 3 ≤ (D6 F L).card := (show 3 ≤ remD6.card by omega).trans (card_le_card (filter_subset _ _))
      omega
    have hD6_eq : D6 F L = rem4 := eq_of_subset_of_card_le hD6_sub (by omega)
    have hM0_empty : M0 = ∅ := by
      by_contra hne; obtain ⟨M, hM⟩ := nonempty_iff_ne_empty.2 hne
      have h2 := two_sdiff g (mem_union_right _ (hM0_out hM))
      have hsub : M \ L ⊆ rem4 \ remD6 := fun z hz => mem_sdiff.2 ⟨(mem_filter.1 (hM0_sub hM)).2 hz,
        fun h => (mem_filter.1 h).2 M hM (mem_sdiff.1 hz).1⟩
      have hsubD : remD6 ⊆ rem4 := (filter_subset _ _).trans hD6_sub
      have := h2.trans (card_le_card hsub)
      rw [card_sdiff_of_subset hsubD, hrem4_4] at this; omega
    -- Alle 6 randen van K₄(rem4) zitten in Anc (want M0 = ∅ is maximaal in OutRem4 ⇒ OutRem4 = ∅!) → u ≤ 3!
    have hOutRem4_empty : OutRem4 = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro E hE
      obtain ⟨M, hM, _⟩ := hM0_max E hE; exact notMem_empty M (hM0_empty ▸ hM)
    have hK4_anc : ∀ x ∈ rem4, ∀ y ∈ rem4, x ≠ y → ∃ M ∈ Anc F L, M \ L = {x, y} := by
      intro x hx y hy hxy
      obtain ⟨N, hNH, hNL, hNeq⟩ := d6_pair_line g h6 (hD6_eq.symm ▸ hx) (mem_sdiff.1 (mem_of_mem_erase (hrem4_sub hy))).2 hxy
      rcases hp_cases hNH with rfl | hA | hO
      · exact absurd rfl hNL
      · exact ⟨N, hA, hNeq⟩
      · exfalso
        have hN_in : N ∈ OutRem4 := mem_filter.2 ⟨hO, by
          rw [hNeq]; intro z hz; rcases mem_insert.1 hz with rfl | hz; exact hx; rw [mem_singleton.1 hz]; exact hy⟩
        exact notMem_empty N (hOutRem4_empty ▸ hN_in)
    -- Elk anker a ∈ L heeft hoogstens 2 lijnen in K₄(rem4), en er zijn 6 lijnen in K₄(rem4) → minstens 3 gebruikte ankers → u ≤ 3!
    have hu_le3 : u F L ≤ 3 := by
      let Used := L.filter (fun a => 0 < r F L a)
      let AncK4 (a : P) : Finset Line := (thru (Anc F L) a).filter (fun M => M \ L ⊆ rem4)
      have hle2 : ∀ a ∈ Used, (AncK4 a).card ≤ 2 := fun a ha => by
        have hpd : (AncK4 a : Set Line).PairwiseDisjoint (fun M => M \ L) := by
          intro M hM N hN hne; rw [Function.onFun, disjoint_left]; intro z hzM hzN
          have hza : z ≠ a := fun h => (mem_sdiff.1 hzM).2 (h ▸ (mem_filter.1 ha).1)
          exact hne (g.eq (mem_filter.1 (mem_thru.1 (mem_filter.1 hM).1).1).1
            (mem_filter.1 (mem_thru.1 (mem_filter.1 hN).1).1).1 hza
            (mem_sdiff.1 hzM).1 (mem_thru.1 (mem_filter.1 hM).1).2
            (mem_sdiff.1 hzN).1 (mem_thru.1 (mem_filter.1 hN).1).2)
        have hsub : (AncK4 a).biUnion (fun M => M \ L) ⊆ rem4 := fun z hz => by
          obtain ⟨M, hM, hzM⟩ := mem_biUnion.1 hz; exact (mem_filter.1 hM).2 hzM
        have h2 : 2 * (AncK4 a).card ≤ ((AncK4 a).biUnion (fun M => M \ L)).card := by
          rw [card_biUnion hpd]
          have hsum := card_nsmul_le_sum (AncK4 a) (fun M => (M \ L).card) 2 (fun M hM =>
            two_sdiff g (mem_union_left _ (mem_thru.1 (mem_filter.1 hM).1).1))
          change (AncK4 a).card * 2 ≤ _ at hsum; omega
        have := h2.trans (card_le_card hsub); omega
      have hge6 : 6 ≤ ∑ a ∈ Used, (AncK4 a).card := by
        have hdisj : (Used : Set P).PairwiseDisjoint AncK4 := by
          intro a ha b hb hab; rw [Function.onFun, disjoint_left]; intro M hMa hMb
          exact (mem_filter.1 (mem_thru.1 (mem_filter.1 hMa).1).1).2.1
            (g.eq (mem_filter.1 (mem_thru.1 (mem_filter.1 hMa).1).1).1 hL hab
              (mem_thru.1 (mem_filter.1 hMa).1).2 (mem_thru.1 (mem_filter.1 hMb).1).2
              (mem_filter.1 ha).1 (mem_filter.1 hb).1)
        rw [← card_biUnion hdisj]
        have h6c : (rem4.powersetCard 2).card = 6 := by rw [card_powersetCard, hrem4_4]; decide
        rw [← h6c]
        refine countVia (rem4.powersetCard 2) (Used.biUnion AncK4) (fun e M => M \ L = e) ?_ ?_
        · intro e he
          obtain ⟨hsub, hc2⟩ := mem_powersetCard.1 he
          obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hc2
          obtain ⟨M, hMA, hMeq⟩ := hK4_anc x (hsub (mem_insert_self _ _)) y (hsub (mem_insert_of_mem (mem_singleton_self _))) hxy
          obtain ⟨a, haM, haL⟩ := not_disjoint_iff.1 (mem_filter.1 hMA).2.2.1
          have haU : a ∈ Used := mem_filter.2 ⟨haL, card_pos.2 ⟨M, mem_thru.2 ⟨hMA, haM⟩⟩⟩
          exact ⟨M, mem_biUnion.2 ⟨a, haU, mem_filter.2 ⟨mem_thru.2 ⟨hMA, haM⟩, hMeq.symm ▸ hsub⟩⟩, hMeq⟩
        · intro e1 _ e2 _ M _ h1 h2; exact h1.symm.trans h2
      have hup : ∑ a ∈ Used, (AncK4 a).card ≤ 2 * Used.card := by
        calc ∑ a ∈ Used, (AncK4 a).card ≤ ∑ _a ∈ Used, 2 := sum_le_sum hle2
          _ = 2 * Used.card := by rw [sum_const]; change Used.card * 2 = _; omega
      have hUge3 : 3 ≤ (L.filter (fun a => 0 < r F L a)).card := by change 3 ≤ Used.card; omega
      unfold u; omega
    -- Kies e1 = de unieke lijn van a0 ∈ R3 binnen rem4, en e2 = de overstaande rand in K₄(rem4)!
    obtain ⟨a0, ha0⟩ := hR3_ne
    obtain ⟨hEqY0, h2_0, hdisj_0⟩ := hR3_part a0 ha0
    obtain ⟨Mu, hMua, huM⟩ := mem_biUnion.1 (hEqY0.symm ▸ hu0Y)
    obtain ⟨Mv, hMva, hvM⟩ := mem_biUnion.1 (hEqY0.symm ▸ hv0Y)
    have hMuv : Mu ≠ Mv := fun h => hHY_not_uv Mu (hAnc_HY Mu (mem_thru.1 hMua).1) ⟨(mem_sdiff.1 huM).1, h ▸ (mem_sdiff.1 hvM).1⟩
    have h1rem : (((thru (Anc F L) a0).erase Mu).erase Mv).card = 1 := by
      rw [card_erase_of_mem (mem_erase.2 ⟨hMuv.symm, hMva⟩), card_erase_of_mem hMua]
      have := (mem_filter.1 ha0).2; unfold r at this; omega
    obtain ⟨e1, he1Eq⟩ := card_eq_one.1 h1rem
    have he1a0 : e1 ∈ thru (Anc F L) a0 := mem_of_mem_erase (mem_of_mem_erase (he1Eq ▸ mem_singleton_self e1))
    have he1_ne_u : e1 ≠ Mu := ne_of_mem_erase (mem_of_mem_erase (he1Eq ▸ mem_singleton_self e1))
    have he1_ne_v : e1 ≠ Mv := ne_of_mem_erase (he1Eq ▸ mem_singleton_self e1)
    have he1_sub : e1 \ L ⊆ rem4 := fun z hz => by
      have hzY : z ∈ Y := (mem_filter.1 (hAnc_HY e1 (mem_thru.1 he1a0).1)).2.2 hz
      have hzu : z ≠ u0 := fun h => disjoint_left.1 (hdisj_0 e1 he1a0 Mu hMua he1_ne_u) hz (h ▸ huM)
      have hzv : z ≠ v0 := fun h => disjoint_left.1 (hdisj_0 e1 he1a0 Mv hMva he1_ne_v) hz (h ▸ hvM)
      exact mem_erase.2 ⟨hzv, mem_erase.2 ⟨hzu, hzY⟩⟩
    have he1_c2 : (e1 \ L).card = 2 := h2_0 e1 he1a0
    have hopp2 : (rem4 \ (e1 \ L)).card = 2 := by rw [card_sdiff_of_subset he1_sub, hrem4_4, he1_c2]
    obtain ⟨p2, q2, hpq2, hoppEq⟩ := card_eq_two.1 hopp2
    have hp2R : p2 ∈ rem4 := (mem_sdiff.1 (hoppEq ▸ mem_insert_self _ _)).1
    have hq2R : q2 ∈ rem4 := (mem_sdiff.1 (hoppEq ▸ mem_insert_of_mem (mem_singleton_self _))).1
    obtain ⟨e2, he2A, he2Eq⟩ := hK4_anc p2 hp2R q2 hq2R hpq2
    -- e1 en e2 zijn disjunct (ook in L, want a0 heeft naast Mu, Mv alleen e1, en e2 ≠ e1, Mu, Mv)!
    have he12_disj : Disjoint e1 e2 := by
      rw [disjoint_left]; intro z hz1 hz2
      by_cases hzL : z ∈ L
      · have hza0 : z = a0 := by
          by_contra hne
          exact (mem_filter.1 (mem_thru.1 he1a0).1).2.1
            (g.eq (mem_filter.1 (mem_thru.1 he1a0).1).1 hL hne hz1 (mem_thru.1 he1a0).2 hzL (mem_filter.1 ha0).1)
        have he2a0 : e2 ∈ thru (Anc F L) a0 := mem_thru.2 ⟨he2A, hza0 ▸ hz2⟩
        have he2_not_u : e2 ≠ Mu := fun h => by
          have hu2 : u0 ∈ ({p2, q2} : Finset P) := he2Eq ▸ h ▸ huM
          rcases mem_insert.1 hu2 with h1 | h1
          · exact ne_of_mem_erase (mem_of_mem_erase hp2R) h1.symm
          · exact ne_of_mem_erase (mem_of_mem_erase hq2R) (mem_singleton.1 h1).symm
        have he2_not_v : e2 ≠ Mv := fun h => by
          have hv2 : v0 ∈ ({p2, q2} : Finset P) := he2Eq ▸ h ▸ hvM
          rcases mem_insert.1 hv2 with h1 | h1
          · exact ne_of_mem_erase hp2R h1.symm
          · exact ne_of_mem_erase hq2R (mem_singleton.1 h1).symm
        have he2_eq_e1 : e2 = e1 := mem_singleton.1 (he1Eq ▸ mem_erase.2 ⟨he2_not_v, mem_erase.2 ⟨he2_not_u, he2a0⟩⟩)
        exact (mem_sdiff.1 (hoppEq ▸ mem_insert_self _ _)).2 (he2_eq_e1 ▸ he2Eq.symm ▸ mem_insert_self _ _)
      · have hz2' : z ∈ rem4 \ (e1 \ L) := hoppEq.symm ▸ he2Eq ▸ mem_sdiff.2 ⟨hz2, hzL⟩
        exact (mem_sdiff.1 hz2').2 (mem_sdiff.2 ⟨hz1, hzL⟩)
    have hCg_pd : ∀ A ∈ ({e1, e2} : Finset Line), ∀ B ∈ ({e1, e2} : Finset Line), A ≠ B → Disjoint A B := by
      intro A hA B hB hne
      rcases mem_insert.1 hA with hA' | hA' <;> rcases mem_insert.1 hB with hB' | hB'
      · exact absurd (hA'.trans hB'.symm) hne
      · rw [hA', mem_singleton.1 hB']; exact he12_disj
      · rw [mem_singleton.1 hA', hB']; exact he12_disj.symm
      · exact absurd ((mem_singleton.1 hA').trans (mem_singleton.1 hB').symm) hne
    obtain ⟨cpLine, hcp⟩ := hex_cp_avoid {e1, e2} hCg_pd
    refine build_2b {e1, e2} (by
        intro M hM; rw [hM0_empty]
        rcases mem_insert.1 hM with hM1 | hM
        · rw [hM1]; exact mem_sdiff.2 ⟨hAnc_HY e1 (mem_thru.1 he1a0).1, notMem_empty _⟩
        · rw [mem_singleton.1 hM]; exact mem_sdiff.2 ⟨hAnc_HY e2 he2A, notMem_empty _⟩)
      hCg_pd cpLine hcp ?_ ?_
    · intro _ x hxD
      right; have hxR : x ∈ rem4 := hD6_sub hxD
      by_cases hxe1 : x ∈ e1 \ L
      · exact ⟨e1, mem_insert_self _ _, (mem_sdiff.1 hxe1).1⟩
      · have hx2 : x ∈ ({p2, q2} : Finset P) := hoppEq ▸ mem_sdiff.2 ⟨hxR, hxe1⟩
        exact ⟨e2, mem_insert_of_mem (mem_singleton_self _), (mem_sdiff.1 (he2Eq.symm ▸ hx2)).1⟩
    · intro _
      -- De 3 punten {x*, u0, v0} = Tstar mijden {e1, e2} en liggen buiten D6 = rem4!
      have hsub : Tstar ⊆ (univ \ L).filter (fun x =>
          (∀ N ∈ ({e1, e2} : Finset Line), x ∉ N) ∧ (x ∈ D6 F L → ∃ M ∈ M0, x ∈ M)) := by
        intro x hx
        have hxX : x ∈ univ \ L := mem_sdiff.2 ⟨mem_univ _, disjoint_left.1 (mem_filter.1 hTstar).2 hx⟩
        have hxNotR : x ∉ rem4 := fun h => by
          rcases mem_insert.1 hx with rfl | hx
          · exact ne_of_mem_erase (hrem4_sub h) rfl
          rcases mem_insert.1 hx with rfl | hx
          · exact ne_of_mem_erase (mem_of_mem_erase h) rfl
          · exact ne_of_mem_erase h (mem_singleton.1 hx)
        refine mem_filter.2 ⟨hxX, ?_, fun hxD => absurd (hD6_sub hxD) hxNotR⟩
        intro N hN hxN
        have hxML : x ∈ N \ L := mem_sdiff.2 ⟨hxN, (mem_sdiff.1 hxX).2⟩
        rcases mem_insert.1 hN with rfl | hN
        · exact hxNotR (he1_sub hxML)
        · rw [mem_singleton.1 hN, he2Eq] at hxML
          rcases mem_insert.1 hxML with rfl | h
          · exact hxNotR hp2R
          · exact hxNotR ((mem_singleton.1 h) ▸ hq2R)
      exact hu_le3.trans (hTstar_card ▸ card_le_card hsub)

end EFL13Rank6
