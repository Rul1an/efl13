module
public import EFL13.R6.KPosS6Ge2
@[expose] public section

/-!
# Tak II (Type 2A): `|S₆| = 0`, uniek verankerde 2-lijn `M* = {a₀, x*, y₀}` volledig gesloten (`KPosType2A`)

Antigravity — Gemini 4 Neon (Extra High), 9 december 2026. Privé en lokaal.

Bewijst onvoorwaardelijk voor elke lineaire ruimte `F` op 13 punten met 6-lijn `L ∈ F`,
`S6 F L = ∅`, buitenpunt `x*` met `o F L x* = 5` op een verankerde 2-lijn
`M* = {a₀, x*, y₀} ∈ Anc F L`, en `R3y := (L.erase a₀).filter (fun a => r F L a = 3)` niet-leeg:
`type2a_colorable : EFL13Completion.Colorable F`.

Structuur van het bewijs (100% gesloten vorm, nul zoekwerk):
1. Basisstructuur rond `x*` en `M*`: `x* ∈ D6`, alle 5 lijnen `{x*, y}` (`y ∈ Y.erase y₀`) zijn
   buiten-2-lijnen; elk `a ∈ R3y` partitioneert `Y` in 3 verankerde 2-lijnen; `gstar` heeft ≤ 2 lijnen.
2. Zuivere vraagreductie:
   * `deg_Anc(y₀) ≥ 2 ⇒ o(y₀) ≤ 4` (dus `y₀ ∉ PiY`).
   * Elk punt `p ∈ Y` met `o(p) = 5` dwingt `|R3y| = 1`, `p ∈ D6Y`, `deg_Anc(p) = 1`, en alle 4
     andere lijnen door `p` zijn 2-lijnen in `OutY`.
   * Gevolg: een `o(x₁) = 4`-vraagpunt van `a₀` (`r(a₀) = 3`) en `PiY_o5` sluiten elkaar uit!
3. "Kies `Cg` EERST, kies daarna kopieën die `Cg` ontwijken":
   * Voor `u = 0`: `Cg = ∅`; `|R3y| ≤ 4` direct, en `|R3y| = 5` (1-factorisatie van `K₆`) paart 2
     disjuncte randen van 2 ankers op één kleur.
   * Voor `u ≥ 1`: kies `(y₁, M₀)` zodat `PiY` gedekt is met `|remD6| ≤ 1` (als `u ≥ 2`) of
     `|remD6| ≤ 3` (als `u = 1`, waarbij `pm = x*` alles in `HY` mijdt). Kies eerst ankerdisjuncte
     `Cg ⊆ HY \ M₀` die `remD6` dekt (`|Cg| ∈ {0, 1, 2}`), en kies daarna kopieën voor elk
     `a ∈ R3y` (2 geldige keuzes, ≤ 1 in `Cg`) en voor `gstar` bij `x₁_copy` (2 lijnen, ≤ 1 in `Cg`).
4. Assemblage met 5 disjuncte kleurklassen: `0` op `L, {x*, y₁}, M₀`; `1..4` op `{x*, c}` en `Ccp`;
   `5..10` op `HY \ (M₀ ∪ Ccp ∪ Cg)` via `hp_sub_r2_six_colorable`; `11` op `M*`; `12` (`γ`) op `Cg`.
-/

namespace EFL13Rank6
open Finset LL EFL13C9Census EFL13K0Census EFL13C1Census

/-! ## 1. Basisstructuur rond `x*`, `M*`, `gstar` en `R3y` -/

private theorem type2a_xstar_struct {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {xStar y0 a0 : P} (hxStarL : xStar ∉ L) (hy0L : y0 ∉ L) (hxy0 : xStar ≠ y0) (ha0L : a0 ∈ L)
    (hMstar : ({a0, xStar, y0} : Line) ∈ Anc F L) (ho5 : o F L xStar = 5) :
    let Y := (univ \ L).erase xStar
    let Mstar : Line := {a0, xStar, y0}
    thru (Anc F L) xStar = {Mstar} ∧
    xStar ∈ D6 F L ∧
    (∀ y ∈ Y.erase y0, ({xStar, y} : Line) ∈ Out F L) ∧
    (∀ M ∈ Hp F L, xStar ∈ M → M = Mstar ∨ ∃ y ∈ Y.erase y0, M = {xStar, y}) := by
  classical
  let Y := (univ \ L).erase xStar
  let Mstar : Line := {a0, xStar, y0}
  have hM_in : Mstar ∈ thru (Anc F L) xStar := mem_thru.2 ⟨hMstar, mem_insert_of_mem (mem_insert_self _ _)⟩
  have hb := outside_budget g hxStarL
  rw [card_outside_seven h6] at hb
  have hAnc1 : (thru (Anc F L) xStar).card = 1 := by
    have hpos : 1 ≤ (thru (Anc F L) xStar).card := card_pos.2 ⟨Mstar, hM_in⟩; omega
  have hthruEq : thru (Anc F L) xStar = {Mstar} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.2 hM_in) (by rw [card_singleton, hAnc1])).symm
  have hxD6 : xStar ∈ D6 F L := mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hxStarL⟩, by rw [hAnc1, ho5]⟩
  have hMstar_sdiff : Mstar \ L = {xStar, y0} := by
    ext z; simp only [Mstar, mem_sdiff, mem_insert, mem_singleton]; constructor
    · rintro ⟨rfl | rfl | rfl, hzL⟩; exact absurd ha0L hzL; exact Or.inl rfl; exact Or.inr rfl
    · rintro (rfl | rfl); exact ⟨Or.inr (Or.inl rfl), hxStarL⟩; exact ⟨Or.inr (Or.inr rfl), hy0L⟩
  have hpair_out : ∀ y ∈ Y.erase y0, ({xStar, y} : Line) ∈ Out F L := by
    intro y hy
    have hyx : y ≠ xStar := ne_of_mem_erase (mem_of_mem_erase hy)
    have hyy0 : y ≠ y0 := ne_of_mem_erase hy
    have hyL : y ∉ L := (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase hy))).2
    obtain ⟨N, hNH, hNL, hNeq⟩ := d6_pair_line g h6 hxD6 hyL hyx.symm
    have hNO : N ∈ Out F L := by
      rcases hp_cases hNH with rfl | hA | hO
      · exact absurd rfl hNL
      · exfalso
        have hNM : N = Mstar := mem_singleton.1 (hthruEq ▸ mem_thru.2 ⟨hA, (mem_sdiff.1 (hNeq.symm ▸ mem_insert_self _ _)).1⟩)
        have hyin : y ∈ ({xStar, y0} : Finset P) := hMstar_sdiff ▸ hNM ▸ hNeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.1 hyin with h | h; exact hyx h; exact hyy0 (mem_singleton.1 h)
      · exact hO
    have hNpair : N = {xStar, y} := by rw [← out_sdiff hNO, hNeq]
    exact hNpair ▸ hNO
  have hhp_cases : ∀ M ∈ Hp F L, xStar ∈ M → M = Mstar ∨ ∃ y ∈ Y.erase y0, M = {xStar, y} := by
    intro M hM hxM
    have hMne : M ≠ L := fun h => hxStarL (h ▸ hxM)
    rcases hp_cases hM with rfl | hA | hO
    · exact absurd rfl hMne
    · exact Or.inl (mem_singleton.1 (hthruEq ▸ mem_thru.2 ⟨hA, hxM⟩))
    · have h2 := d6_all_pairs g h6 hxD6 hM hMne hxM
      obtain ⟨y, hyML, hyx⟩ := exists_mem_ne (s := M \ L) (by omega) xStar
      have hyy0 : y ≠ y0 := fun h => by
        have hEq := g.eq (mem_filter.1 hO).1 (mem_filter.1 hMstar).1 hxy0 hxM (h ▸ (mem_sdiff.1 hyML).1)
          (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        exact disjoint_left.1 anc_disjoint_out hMstar (hEq ▸ hO)
      have hMpair : M = {xStar, y} := by
        rw [← out_sdiff hO]
        exact (eq_of_subset_of_card_le (fun z hz => by
          rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hxM, hxStarL⟩
          rw [mem_singleton.1 hz]; exact hyML) (by rw [card_pair hyx.symm, h2])).symm
      exact Or.inr ⟨y, mem_erase.2 ⟨hyy0, mem_erase.2 ⟨hyx, mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hyML).2⟩⟩⟩, hMpair⟩
  exact ⟨hthruEq, hxD6, hpair_out, hhp_cases⟩

private theorem type2a_r3_partition {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {xStar y0 a0 : P} (hxStarL : xStar ∉ L) (ha0L : a0 ∈ L)
    (hMstar : ({a0, xStar, y0} : Line) ∈ Anc F L) (hthruX : thru (Anc F L) xStar = {{a0, xStar, y0}})
    {a : P} (haL : a ∈ L) (haa0 : a ≠ a0) (hra3 : r F L a = 3) :
    (thru (Anc F L) a).biUnion (fun M => M \ L) = (univ \ L).erase xStar ∧
    (∀ M ∈ thru (Anc F L) a, (M \ L).card = 2) ∧
    (thru (Anc F L) a : Set Line).PairwiseDisjoint (fun M => M \ L) := by
  let Y := (univ \ L).erase xStar
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hxStarL⟩), card_outside_seven h6]
  have hpd : (thru (Anc F L) a : Set Line).PairwiseDisjoint (fun M => M \ L) := fun M hM N hN hne => by
    rw [Function.onFun, disjoint_left]; intro z hz1 hz2
    exact hne (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1
      (fun (h : z = a) => (mem_sdiff.1 hz1).2 (by rw [h]; exact haL)) (mem_sdiff.1 hz1).1 (mem_thru.1 hM).2 (mem_sdiff.1 hz2).1 (mem_thru.1 hN).2)
  have hnotx : ∀ M ∈ thru (Anc F L) a, xStar ∉ M := fun M hMa hxM => by
    have hEq : M = {a0, xStar, y0} := mem_singleton.1 (hthruX ▸ mem_thru.2 ⟨(mem_thru.1 hMa).1, hxM⟩)
    exact (mem_filter.1 hMstar).2.1 (g.eq (mem_filter.1 hMstar).1 hL haa0 (hEq ▸ (mem_thru.1 hMa).2) (mem_insert_self _ _) haL ha0L)
  have hsub : (thru (Anc F L) a).biUnion (fun M => M \ L) ⊆ Y := fun z hz => by
    obtain ⟨M, hMa, hzM⟩ := mem_biUnion.1 hz
    exact mem_erase.2 ⟨fun h => hnotx M hMa (h ▸ (mem_sdiff.1 hzM).1), mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hzM).2⟩⟩
  have hlow : 6 ≤ ((thru (Anc F L) a).biUnion (fun M => M \ L)).card := by
    rw [card_biUnion hpd]
    have hs := card_nsmul_le_sum (thru (Anc F L) a) (fun M => (M \ L).card) 2 fun M hM => two_sdiff g (mem_union_left _ (mem_thru.1 hM).1)
    unfold r at hra3; change (thru (Anc F L) a).card * 2 ≤ _ at hs; omega
  have hEqY : (thru (Anc F L) a).biUnion (fun M => M \ L) = Y := eq_of_subset_of_card_le hsub (by omega)
  have hcard2 : ∀ M ∈ thru (Anc F L) a, (M \ L).card = 2 := fun M hMa => by
    have hge2 := two_sdiff g (mem_union_left _ (mem_thru.1 hMa).1)
    by_contra hne
    have hsum : 7 ≤ ∑ N ∈ thru (Anc F L) a, (N \ L).card := by
      rw [← add_sum_erase _ _ hMa]
      have hrest := card_nsmul_le_sum ((thru (Anc F L) a).erase M) (fun N => (N \ L).card) 2
        (fun N hN => two_sdiff g (mem_union_left _ (mem_thru.1 (mem_of_mem_erase hN)).1))
      change ((thru (Anc F L) a).erase M).card * 2 ≤ _ at hrest; rw [card_erase_of_mem hMa] at hrest; unfold r at hra3; omega
    have h6c := congrArg Finset.card hEqY; rw [card_biUnion hpd, hY6] at h6c; omega
  exact ⟨hEqY, hcard2, hpd⟩

private theorem type2a_r_le3 {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {xStar y0 a0 : P} (hxStarL : xStar ∉ L) (hy0L : y0 ∉ L) (hxy0 : xStar ≠ y0) (ha0L : a0 ∈ L)
    (hMstar : ({a0, xStar, y0} : Line) ∈ Anc F L) (hthruX : thru (Anc F L) xStar = {{a0, xStar, y0}}) :
    (∀ a ∈ L, r F L a ≤ 3) ∧
    (∀ M ∈ (thru (Anc F L) a0).erase {a0, xStar, y0}, M \ L ⊆ ((univ \ L).erase xStar).erase y0) := by
  let Y := (univ \ L).erase xStar
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hxStarL⟩), card_outside_seven h6]
  have hy0Y : y0 ∈ Y := mem_erase.2 ⟨hxy0.symm, mem_sdiff.2 ⟨mem_univ _, hy0L⟩⟩
  have hgstar_sub : ∀ M ∈ (thru (Anc F L) a0).erase {a0, xStar, y0}, M \ L ⊆ Y.erase y0 := fun M hM z hz => by
    have hMa0 := mem_of_mem_erase hM; have hMne := ne_of_mem_erase hM
    have hzx : z ≠ xStar := fun h => hMne (mem_singleton.1 (hthruX ▸ mem_thru.2 ⟨(mem_thru.1 hMa0).1, h ▸ (mem_sdiff.1 hz).1⟩))
    have hzy0 : z ≠ y0 := fun h => hMne (g.eq (mem_filter.1 (mem_thru.1 hMa0).1).1 (mem_filter.1 hMstar).1
      (fun (h' : y0 = a0) => hy0L (by rw [h']; exact ha0L)) (h ▸ (mem_sdiff.1 hz).1) (mem_thru.1 hMa0).2
      (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) (mem_insert_self _ _))
    exact mem_erase.2 ⟨hzy0, mem_erase.2 ⟨hzx, mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩⟩⟩
  refine ⟨fun a haL => ?_, hgstar_sub⟩
  by_cases haa0 : a = a0
  · rw [haa0]
    let gs := (thru (Anc F L) a0).erase {a0, xStar, y0}
    have hpd : (gs : Set Line).PairwiseDisjoint (fun M => M \ L) := fun M hM N hN hne => by
      rw [Function.onFun, disjoint_left]; intro z hz1 hz2
      exact hne (g.eq (mem_filter.1 (mem_thru.1 (mem_of_mem_erase hM)).1).1 (mem_filter.1 (mem_thru.1 (mem_of_mem_erase hN)).1).1
        (fun (h : z = a0) => (mem_sdiff.1 hz1).2 (by rw [h]; exact ha0L)) (mem_sdiff.1 hz1).1 (mem_thru.1 (mem_of_mem_erase hM)).2
        (mem_sdiff.1 hz2).1 (mem_thru.1 (mem_of_mem_erase hN)).2)
    have hsub : gs.biUnion (fun M => M \ L) ⊆ Y.erase y0 := fun z hz => by
      obtain ⟨M, hM, hzM⟩ := mem_biUnion.1 hz; exact hgstar_sub M hM hzM
    have h2 : 2 * gs.card ≤ (gs.biUnion (fun M => M \ L)).card := by
      rw [card_biUnion hpd]
      have hs := card_nsmul_le_sum gs (fun M => (M \ L).card) 2 fun M hM => two_sdiff g (mem_union_left _ (mem_thru.1 (mem_of_mem_erase hM)).1)
      change gs.card * 2 ≤ _ at hs; omega
    have hle5 : (Y.erase y0).card = 5 := by rw [card_erase_of_mem hy0Y, hY6]
    have hle2 : gs.card ≤ 2 := by have := h2.trans ((card_le_card hsub).trans_eq hle5); omega
    have hMin : ({a0, xStar, y0} : Line) ∈ thru (Anc F L) a0 := mem_thru.2 ⟨hMstar, mem_insert_self _ _⟩
    have hc := card_erase_of_mem hMin; unfold r; change gs.card = (thru (Anc F L) a0).card - 1 at hc; omega
  · have hpd : (thru (Anc F L) a : Set Line).PairwiseDisjoint (fun M => M \ L) := fun M hM N hN hne => by
      rw [Function.onFun, disjoint_left]; intro z hz1 hz2
      exact hne (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1
        (fun (h : z = a) => (mem_sdiff.1 hz1).2 (by rw [h]; exact haL)) (mem_sdiff.1 hz1).1 (mem_thru.1 hM).2 (mem_sdiff.1 hz2).1 (mem_thru.1 hN).2)
    have hsub : (thru (Anc F L) a).biUnion (fun M => M \ L) ⊆ Y := fun z hz => by
      obtain ⟨M, hMa, hzM⟩ := mem_biUnion.1 hz
      refine mem_erase.2 ⟨fun h => ?_, mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hzM).2⟩⟩
      have hEq : M = {a0, xStar, y0} := mem_singleton.1 (hthruX ▸ mem_thru.2 ⟨(mem_thru.1 hMa).1, h ▸ (mem_sdiff.1 hzM).1⟩)
      exact (mem_filter.1 hMstar).2.1 (g.eq (mem_filter.1 hMstar).1 hL haa0 (hEq ▸ (mem_thru.1 hMa).2) (mem_insert_self _ _) haL ha0L)
    have h2 : 2 * r F L a ≤ ((thru (Anc F L) a).biUnion (fun M => M \ L)).card := by
      rw [card_biUnion hpd]
      have hs := card_nsmul_le_sum (thru (Anc F L) a) (fun M => (M \ L).card) 2 fun M hM => two_sdiff g (mem_union_left _ (mem_thru.1 hM).1)
      unfold r; change (thru (Anc F L) a).card * 2 ≤ _ at hs; omega
    have := h2.trans ((card_le_card hsub).trans_eq hY6); omega

/-! ## 2. Universele assemblage voor Type 2A (`build_2a`) -/

private theorem build_2a {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6) (hS6 : (S6 F L).card = 0)
    {xStar y0 a0 : P} (hxStarL : xStar ∉ L) (hy0L : y0 ∉ L) (hxy0 : xStar ≠ y0) (ha0L : a0 ∈ L)
    (hMstar : ({a0, xStar, y0} : Line) ∈ Anc F L) (ho5 : o F L xStar = 5)
    (y1 : P) (hy1 : y1 ∈ ((univ \ L).erase xStar).erase y0)
    (M0 : Finset Line)
    (hM0_sub : M0 ⊆ (Out F L).filter (fun M => M \ L ⊆ (univ \ L).erase xStar))
    (hM0_noty1 : ∀ M ∈ M0, y1 ∉ M)
    (hM0_pd : ∀ A ∈ M0, ∀ B ∈ M0, A ≠ B → Disjoint A B)
    (hM0_pi : ∀ a ∈ L, 1 ≤ r F L a → ∀ x ∈ (univ \ L).erase xStar, ({a, x} : Line) ∈ F →
      6 < r F L a + o F L x → x = y1 ∨ ∃ M ∈ M0, x ∈ M)
    (Cg : Finset Line)
    (hCg_sub : Cg ⊆ (Hp F L).filter (fun M => M ≠ L ∧ M \ L ⊆ (univ \ L).erase xStar) \ M0)
    (hCg_pd : ∀ A ∈ Cg, ∀ B ∈ Cg, A ≠ B → Disjoint A B)
    (Ccp : Finset Line) (cpCol : Line → P)
    (hCcp_anc : Ccp ⊆ (Anc F L).erase {a0, xStar, y0})
    (hCcp_disj_Cg : Disjoint Ccp Cg)
    (hcp_col : ∀ M ∈ Ccp, cpCol M ∈ (((univ \ L).erase xStar).erase y0).erase y1 ∧ cpCol M ∉ M)
    (hcp_proper : ∀ M ∈ Ccp, ∀ N ∈ Ccp, M ≠ N → cpCol M = cpCol N → Disjoint M N)
    (hcp_R3y : ∀ a ∈ (L.erase a0).filter (fun a => r F L a = 3), ∃ M ∈ Ccp, M ∈ thru (Anc F L) a)
    (hcp_x1 : ∀ x ∈ (univ \ L).erase xStar, r F L a0 = 3 → o F L x = 5 → ({a0, x} : Line) ∈ F →
      ∃ M ∈ Ccp, M ∈ thru (Anc F L) a0 ∧ cpCol M = x)
    (hD6_cov : u F L > 0 → ∀ x ∈ D6 F L, x = xStar ∨ x = y1 ∨ (∃ M ∈ M0, x ∈ M) ∨ (∃ N ∈ Cg, x ∈ N))
    (hGpm_card : u F L > 0 → u F L ≤ ((univ \ L).filter (fun x =>
      (∀ N ∈ Cg, x ∉ N) ∧ (x ∈ D6 F L → x = xStar ∨ x = y1 ∨ ∃ M ∈ M0, x ∈ M))).card) :
    EFL13Completion.Colorable F := by
  classical
  let Y := (univ \ L).erase xStar
  let Mstar : Line := {a0, xStar, y0}
  have hxStarX : xStar ∈ univ \ L := mem_sdiff.2 ⟨mem_univ _, hxStarL⟩
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem hxStarX, card_outside_seven h6]
  have hy0Y : y0 ∈ Y := mem_erase.2 ⟨hxy0.symm, mem_sdiff.2 ⟨mem_univ _, hy0L⟩⟩
  let rem4 := (Y.erase y0).erase y1
  have hrem4_4 : rem4.card = 4 := by rw [card_erase_of_mem hy1, card_erase_of_mem hy0Y, hY6]
  obtain ⟨hthruX, hxD6, hpair_out, hxHp⟩ := type2a_xstar_struct g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5
  obtain ⟨hr_le3, hgstar_sub⟩ := type2a_r_le3 g hL h6 hxStarL hy0L hxy0 ha0L hMstar hthruX
  let HY := (Hp F L).filter (fun M => M ≠ L ∧ M \ L ⊆ Y)
  have hM0_out : ∀ M ∈ M0, M ∈ Out F L := fun M hM => (mem_filter.1 (hM0_sub hM)).1
  have hM0_HY : ∀ M ∈ M0, M ∈ HY := fun M hM => by
    have hO := hM0_out M hM; have h2 := two_sdiff g (mem_union_right _ hO)
    exact mem_filter.2 ⟨out_subset_hp g hO, fun h => by rw [h, sdiff_self] at h2; simp at h2, (mem_filter.1 (hM0_sub hM)).2⟩
  have hAnc_ne_HY : ∀ M ∈ (Anc F L).erase Mstar, M ∈ HY := fun M hM => by
    have hMA := mem_of_mem_erase hM; have h2 := two_sdiff g (mem_union_left _ hMA)
    refine mem_filter.2 ⟨mem_filter.2 ⟨(mem_filter.1 hMA).1, Or.inr h2⟩,
      fun h => by rw [h, sdiff_self] at h2; simp at h2, fun z hz => mem_erase.2 ⟨fun h => ?_, mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩⟩⟩
    exact ne_of_mem_erase hM (mem_singleton.1 (hthruX ▸ mem_thru.2 ⟨hMA, h ▸ (mem_sdiff.1 hz).1⟩))
  have hCcp_HY : ∀ M ∈ Ccp, M ∈ HY := fun M hM => hAnc_ne_HY M (hCcp_anc hM)
  have hCcp_disj_M0 : Disjoint Ccp M0 := disjoint_left.2 fun M h1 h2 =>
    disjoint_left.1 anc_disjoint_out (mem_of_mem_erase (hCcp_anc h1)) (hM0_out M h2)
  let Hrem := HY \ (M0 ∪ Ccp ∪ Cg)
  have hHrem_r2 : ∀ a ∈ L, (Hrem.filter (fun M => a ∈ M)).card ≤ 2 := fun a haL => by
    by_cases haa0 : a = a0
    · rw [haa0]
      have hsub : Hrem.filter (fun M => a0 ∈ M) ⊆ (thru (Anc F L) a0).erase Mstar := fun M hM => by
        obtain ⟨hMrem, ha0M⟩ := mem_filter.1 hM; have hMHY := (mem_sdiff.1 hMrem).1
        have hMA : M ∈ Anc F L := by
          rcases hp_cases (mem_filter.1 hMHY).1 with h | hA | hO
          · exact absurd h (mem_filter.1 hMHY).2.1
          · exact hA
          · exact absurd ha0L (disjoint_left.1 (mem_filter.1 hO).2 ha0M)
        refine mem_erase.2 ⟨fun h => ne_of_mem_erase ((mem_filter.1 hMHY).2.2 (mem_sdiff.2 ⟨h ▸ mem_insert_of_mem (mem_insert_self _ _), hxStarL⟩)) rfl,
          mem_thru.2 ⟨hMA, ha0M⟩⟩
      have hMin : Mstar ∈ thru (Anc F L) a0 := mem_thru.2 ⟨hMstar, mem_insert_self _ _⟩
      have h3 := hr_le3 a0 ha0L; unfold r at h3
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hMin]; omega)
    · by_cases haR3 : r F L a = 3
      · obtain ⟨Mc, hMcC, hMca⟩ := hcp_R3y a (mem_filter.2 ⟨mem_erase.2 ⟨haa0, haL⟩, haR3⟩)
        have hsub : Hrem.filter (fun M => a ∈ M) ⊆ (thru (Anc F L) a).erase Mc := fun M hM => by
          obtain ⟨hMrem, haM⟩ := mem_filter.1 hM; obtain ⟨hMHY, hnot⟩ := mem_sdiff.1 hMrem
          have hMA : M ∈ Anc F L := by
            rcases hp_cases (mem_filter.1 hMHY).1 with h | hA | hO
            · exact absurd h (mem_filter.1 hMHY).2.1
            · exact hA
            · exact absurd haL (disjoint_left.1 (mem_filter.1 hO).2 haM)
          exact mem_erase.2 ⟨fun h => hnot (mem_union_left _ (mem_union_right _ (h ▸ hMcC))), mem_thru.2 ⟨hMA, haM⟩⟩
        unfold r at haR3
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hMca, haR3])
      · have hsub : Hrem.filter (fun M => a ∈ M) ⊆ thru (Anc F L) a := fun M hM => by
          obtain ⟨hMrem, haM⟩ := mem_filter.1 hM; have hMHY := (mem_sdiff.1 hMrem).1
          have hMA : M ∈ Anc F L := by
            rcases hp_cases (mem_filter.1 hMHY).1 with h | hA | hO
            · exact absurd h (mem_filter.1 hMHY).2.1
            · exact hA
            · exact absurd haL (disjoint_left.1 (mem_filter.1 hO).2 haM)
          exact mem_thru.2 ⟨hMA, haM⟩
        have h3 := hr_le3 a haL; unfold r at h3 haR3; exact (card_le_card hsub).trans (by omega)
  obtain ⟨c6, hc6⟩ := hp_sub_r2_six_colorable g hL h6 hxStarX Hrem
    (fun M hM => (mem_filter.1 (mem_sdiff.1 hM).1).1)
    (fun M hM => (mem_filter.1 (mem_sdiff.1 hM).1).2.1)
    (fun M hM => (mem_filter.1 (mem_sdiff.1 hM).1).2.2) hHrem_r2
  let e4 : Fin 4 ≃ ↥rem4 := (rem4.equivFin.trans (finCongr hrem4_4)).symm
  let colOf (y : P) : Fin 13 := if h : y ∈ rem4 then ⟨(e4.symm ⟨y, h⟩).val + 1, by omega⟩ else 0
  have hcolOf_range : ∀ y ∈ rem4, 1 ≤ (colOf y).val ∧ (colOf y).val ≤ 4 := fun y hy => by
    simp only [colOf, dite_eq_left hy]; have := (e4.symm ⟨y, hy⟩).isLt; omega
  have hcolOf_inj : ∀ y1' ∈ rem4, ∀ y2' ∈ rem4, colOf y1' = colOf y2' → y1' = y2' := fun y1' h1 y2' h2 hEq => by
    simp only [colOf, dite_eq_left h1, dite_eq_left h2] at hEq
    have hval : (e4.symm ⟨y1', h1⟩).val = (e4.symm ⟨y2', h2⟩).val := by
      have h := congrArg Fin.val hEq; dsimp at h; omega
    exact congrArg Subtype.val (e4.symm.injective (Fin.ext hval))
  -- Kleuring c0: 0 op L, {x*, y1}, M0; 1..4 op {x*, y} (y ∈ rem4) en Ccp; 5..10 op Hrem; 11 op M*; 12 op Cg!
  let c0 : Line → Fin 13 := fun M =>
    if M = L ∨ M = {xStar, y1} ∨ M ∈ M0 then 0
    else if M = Mstar then 11
    else if M ∈ Cg then 12
    else if M ∈ Ccp then colOf (cpCol M)
    else if hyM : ∃ y ∈ rem4, M = {xStar, y} then colOf (Classical.choose hyM)
    else ⟨(c6 M).val + 5, by omega⟩
  have hnot_xS_HY : ∀ M ∈ HY, xStar ∉ M := fun M hM hxM =>
    ne_of_mem_erase ((mem_filter.1 hM).2.2 (mem_sdiff.2 ⟨hxM, hxStarL⟩)) rfl
  have hnot_Mstar_HY : ∀ M ∈ HY, M ≠ Mstar := fun M hM h => hnot_xS_HY M hM (h ▸ mem_insert_of_mem (mem_insert_self _ _))
  have hnot_pair_HY : ∀ M ∈ HY, ∀ y ∈ Y, M ≠ {xStar, y} := fun M hM _ _ h => hnot_xS_HY M hM (h ▸ mem_insert_self _ _)
  have hMstar_neL : Mstar ≠ L := (mem_filter.1 hMstar).2.1
  have hMstar_ne_pair : ∀ y ∈ Y, Mstar ≠ {xStar, y} := fun y _ h => by
    have ha0in : a0 ∈ ({xStar, y} : Finset P) := h ▸ mem_insert_self _ _
    rcases mem_insert.1 ha0in with h' | h'
    · exact hxStarL (h' ▸ ha0L)
    · exact (mem_sdiff.1 (mem_of_mem_erase (by assumption : y ∈ Y))).2 ((mem_singleton.1 h') ▸ ha0L)
  have hc_L : c0 L = 0 := by simp [c0]
  have hc_y1 : c0 {xStar, y1} = 0 := by simp [c0]
  have hc_M0 : ∀ M ∈ M0, c0 M = 0 := fun M hM => by simp [c0, hM]
  have hc_Mstar : c0 Mstar = 11 := by
    have hnotM0 : Mstar ∉ M0 := fun h => hnot_Mstar_HY Mstar (hM0_HY Mstar h) rfl
    simp only [c0, hMstar_neL, hMstar_ne_pair y1 (mem_of_mem_erase hy1), hnotM0, or_self, ite_false, ite_true]
  have hc_Cg : ∀ M ∈ Cg, c0 M = 12 := fun M hM => by
    have hMHY := (mem_sdiff.1 (hCg_sub hM)).1; have hnotM0 := (mem_sdiff.1 (hCg_sub hM)).2
    simp [c0, (mem_filter.1 hMHY).2.1, hnot_pair_HY M hMHY y1 (mem_of_mem_erase hy1), hnotM0, hnot_Mstar_HY M hMHY, hM]
  have hc_Ccp : ∀ M ∈ Ccp, c0 M = colOf (cpCol M) := fun M hM => by
    have hMHY := hCcp_HY M hM
    simp [c0, (mem_filter.1 hMHY).2.1, hnot_pair_HY M hMHY y1 (mem_of_mem_erase hy1),
      disjoint_left.1 hCcp_disj_M0 hM, hnot_Mstar_HY M hMHY, disjoint_left.1 hCcp_disj_Cg hM, hM]
  have hc_pair : ∀ y ∈ rem4, c0 {xStar, y} = colOf y := fun y hy => by
    have hyY : y ∈ Y := mem_of_mem_erase (mem_of_mem_erase hy)
    have hneL : ({xStar, y} : Line) ≠ L := fun h => hxStarL (h ▸ mem_insert_self _ _)
    have hney1 : ({xStar, y} : Line) ≠ {xStar, y1} := fun h => by
      have hm : y ∈ ({xStar, y1} : Finset P) := h ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.1 hm with h' | h'; exact ne_of_mem_erase hyY h'; exact ne_of_mem_erase hy (mem_singleton.1 h')
    have hnotM0 : ({xStar, y} : Line) ∉ M0 := fun h => hnot_pair_HY _ (hM0_HY _ h) y hyY rfl
    have hnotCg : ({xStar, y} : Line) ∉ Cg := fun h => hnot_pair_HY _ (mem_sdiff.1 (hCg_sub h)).1 y hyY rfl
    have hnotCcp : ({xStar, y} : Line) ∉ Ccp := fun h => hnot_pair_HY _ (hCcp_HY _ h) y hyY rfl
    have hex : ∃ z ∈ rem4, ({xStar, y} : Line) = {xStar, z} := ⟨y, hy, rfl⟩
    simp only [c0, hneL, hney1, hnotM0, (hMstar_ne_pair y hyY).symm, hnotCg, hnotCcp, or_self, ite_false, dite_eq_left hex]
    have hEq : Classical.choose hex = y := by
      let z := Classical.choose hex; have hzs : z ∈ rem4 ∧ ({xStar, y} : Line) = {xStar, z} := Classical.choose_spec hex
      have hm : z ∈ ({xStar, y} : Finset P) := by rw [hzs.2]; exact mem_insert_of_mem (mem_singleton_self z)
      rcases mem_insert.1 hm with h | h; exact absurd h (ne_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hzs.1))); exact mem_singleton.1 h
    rw [hEq]
  have hc_Hrem : ∀ M ∈ Hrem, c0 M = ⟨(c6 M).val + 5, by omega⟩ := fun M hM => by
    obtain ⟨hMHY, hnot⟩ := mem_sdiff.1 hM
    have hnotM0 : M ∉ M0 := fun h => hnot (mem_union_left _ (mem_union_left _ h))
    have hnotCcp : M ∉ Ccp := fun h => hnot (mem_union_left _ (mem_union_right _ h))
    have hnotCg : M ∉ Cg := fun h => hnot (mem_union_right _ h)
    have hnotP : ¬ (∃ y ∈ rem4, M = {xStar, y}) := fun ⟨y, hy, h⟩ => hnot_pair_HY M hMHY y (mem_of_mem_erase (mem_of_mem_erase hy)) h
    simp only [c0, (mem_filter.1 hMHY).2.1, hnot_pair_HY M hMHY y1 (mem_of_mem_erase hy1), hnotM0, hnot_Mstar_HY M hMHY,
      hnotCg, hnotCcp, or_self, ite_false, dite_eq_right hnotP]
  have hHp_part : ∀ M ∈ Hp F L, M = L ∨ M = {xStar, y1} ∨ M ∈ M0 ∨ M = Mstar ∨ M ∈ Cg ∨ M ∈ Ccp ∨ (∃ y ∈ rem4, M = {xStar, y}) ∨ M ∈ Hrem := fun M hM => by
    by_cases hML : M = L; · exact Or.inl hML
    by_cases hxM : xStar ∈ M
    · rcases hxHp M hM hxM with rfl | ⟨y, hy, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · by_cases hyy1 : y = y1; · exact Or.inr (Or.inl (by rw [hyy1]))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, mem_erase.2 ⟨hyy1, hy⟩, rfl⟩))))))
    · have hMHY : M ∈ HY := mem_filter.2 ⟨hM, hML, fun z hz => mem_erase.2 ⟨fun h => hxM (h ▸ (mem_sdiff.1 hz).1), mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩⟩⟩
      by_cases hMM0 : M ∈ M0; · exact Or.inr (Or.inr (Or.inl hMM0))
      by_cases hMCg : M ∈ Cg; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hMCg))))
      by_cases hMCcp : M ∈ Ccp; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hMCcp)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_sdiff.2 ⟨hMHY, by simp [hMM0, hMCcp, hMCg]⟩)))))))
  -- 5-klassen properness ({0}, {1..4}, {5..10}, {11}, {12}):
  have hproper : ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c0 M ≠ c0 N := by
    have hdisj_L_p1 : Disjoint L ({xStar, y1} : Line) := disjoint_left.2 fun z hzL hzP => by
      rcases mem_insert.1 hzP with rfl | h; exact hxStarL hzL; exact (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase hy1))).2 ((mem_singleton.1 h) ▸ hzL)
    have hdisj_p1_M0 : ∀ M ∈ M0, Disjoint ({xStar, y1} : Line) M := fun M hM => disjoint_left.2 fun z hzP hzM => by
      rcases mem_insert.1 hzP with rfl | h; exact hnot_xS_HY M (hM0_HY M hM) hzM; exact hM0_noty1 M hM ((mem_singleton.1 h) ▸ hzM)
    have hvb : ∀ M ∈ Hp F L,
        ((M = L ∨ M = {xStar, y1} ∨ M ∈ M0) ∧ (c0 M).val = 0) ∨
        ((M ∈ Ccp ∨ ∃ y ∈ rem4, M = {xStar, y}) ∧ 1 ≤ (c0 M).val ∧ (c0 M).val ≤ 4) ∨
        (M ∈ Hrem ∧ 5 ≤ (c0 M).val ∧ (c0 M).val ≤ 10) ∨
        (M = Mstar ∧ (c0 M).val = 11) ∨
        (M ∈ Cg ∧ (c0 M).val = 12) := fun M hM => by
      rcases hHp_part M hM with rfl | rfl | hMM0 | rfl | hMCg | hMCcp | ⟨y, hy, rfl⟩ | hMrem
      · exact Or.inl ⟨Or.inl rfl, by rw [hc_L]; rfl⟩
      · exact Or.inl ⟨Or.inr (Or.inl rfl), by rw [hc_y1]; rfl⟩
      · exact Or.inl ⟨Or.inr (Or.inr hMM0), by rw [hc_M0 M hMM0]; rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hc_Mstar]; rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hMCg, by rw [hc_Cg M hMCg]; rfl⟩)))
      · exact Or.inr (Or.inl ⟨Or.inl hMCcp, by rw [hc_Ccp M hMCcp]; exact hcolOf_range _ (hcp_col M hMCcp).1⟩)
      · exact Or.inr (Or.inl ⟨Or.inr ⟨y, hy, rfl⟩, by rw [hc_pair y hy]; exact hcolOf_range y hy⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hMrem, by rw [hc_Hrem M hMrem]; dsimp; have := (c6 M).isLt; omega⟩))
    intro M hM N hN hne hnd hEq
    have hvEq := congrArg Fin.val hEq
    rcases hvb M hM with ⟨hM0, hMv⟩ | ⟨hM1, hMv1, hMv4⟩ | ⟨hM2, hMv5, hMv10⟩ | ⟨rfl, hMv⟩ | ⟨hM4, hMv⟩ <;>
      rcases hvb N hN with ⟨hN0, hNv⟩ | ⟨hN1, hNv1, hNv4⟩ | ⟨hN2, hNv5, hNv10⟩ | ⟨rfl, hNv⟩ | ⟨hN4, hNv⟩
    · rcases hM0 with rfl | rfl | hMM0 <;> rcases hN0 with rfl | rfl | hNM0
      · exact hne rfl
      · exact hnd hdisj_L_p1
      · exact hnd (mem_filter.1 (hM0_out N hNM0)).2.symm
      · exact hnd hdisj_L_p1.symm
      · exact hne rfl
      · exact hnd (hdisj_p1_M0 N hNM0)
      · exact hnd (mem_filter.1 (hM0_out M hMM0)).2
      · exact hnd (hdisj_p1_M0 M hMM0).symm
      · exact hnd (hM0_pd M hMM0 N hNM0 hne)
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases hM1 with hMC | ⟨ym, hym, rfl⟩ <;> rcases hN1 with hNC | ⟨yn, hyn, rfl⟩
      · rw [hc_Ccp M hMC, hc_Ccp N hNC] at hEq
        exact hnd (hcp_proper M hMC N hNC hne (hcolOf_inj _ (hcp_col M hMC).1 _ (hcp_col N hNC).1 hEq))
      · rw [hc_Ccp M hMC, hc_pair yn hyn] at hEq
        have hcEq := hcolOf_inj _ (hcp_col M hMC).1 yn hyn hEq
        obtain ⟨p, hpM, hpN⟩ := not_disjoint_iff.1 hnd
        rcases mem_insert.1 hpN with rfl | h; exact hnot_xS_HY M (hCcp_HY M hMC) hpM
        exact (hcp_col M hMC).2 (hcEq ▸ (mem_singleton.1 h) ▸ hpM)
      · rw [hc_pair ym hym, hc_Ccp N hNC] at hEq
        have hcEq := hcolOf_inj ym hym _ (hcp_col N hNC).1 hEq
        obtain ⟨p, hpM, hpN⟩ := not_disjoint_iff.1 hnd
        rcases mem_insert.1 hpM with rfl | h; exact hnot_xS_HY N (hCcp_HY N hNC) hpN
        exact (hcp_col N hNC).2 (hcEq.symm ▸ (mem_singleton.1 h) ▸ hpN)
      · rw [hc_pair ym hym, hc_pair yn hyn] at hEq
        exact hne (congrArg (fun z => ({xStar, z} : Line)) (hcolOf_inj ym hym yn hyn hEq))
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hc_Hrem M hM2, hc_Hrem N hN2] at hEq
      exact hc6 M hM2 N hN2 hne hnd (Fin.ext (by have := Fin.ext_iff.1 hEq; dsimp at this; omega))
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact hne rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact hnd (hCg_pd M hM4 N hN4 hne)
  have hcol0_of : ∀ x ∉ L, (x = xStar ∨ x = y1 ∨ ∃ M ∈ M0, x ∈ M) → (0 : Fin 13) ∈ cols F L c0 x := fun x _ h => by
    have hO1 := hpair_out y1 hy1
    rcases h with hxS | hy1' | ⟨M, hM, hxM⟩
    · rw [hxS]; exact mem_image.2 ⟨({xStar, y1} : Line), mem_thru.2 ⟨out_subset_hp g hO1, mem_insert_self _ _⟩, hc_y1⟩
    · rw [hy1']; exact mem_image.2 ⟨({xStar, y1} : Line), mem_thru.2 ⟨out_subset_hp g hO1, mem_insert_of_mem (mem_singleton_self _)⟩, hc_y1⟩
    · exact mem_image.2 ⟨M, mem_thru.2 ⟨(mem_filter.1 (hM0_HY M hM)).1, hxM⟩, hc_M0 M hM⟩
  have hno12_of : ∀ x : P, (∀ N ∈ Cg, x ∉ N) → (12 : Fin 13) ∉ cols F L c0 x := fun x hnot h12 => by
    obtain ⟨M, hM, hMc⟩ := mem_image.1 h12
    rcases hHp_part M (mem_thru.1 hM).1 with rfl | rfl | hMM0 | rfl | hMCg | hMCcp | ⟨y, hy, rfl⟩ | hMrem
    · rw [hc_L] at hMc; exact absurd hMc (by decide)
    · rw [hc_y1] at hMc; exact absurd hMc (by decide)
    · rw [hc_M0 M hMM0] at hMc; exact absurd hMc (by decide)
    · rw [hc_Mstar] at hMc; exact absurd hMc (by decide)
    · exact hnot M hMCg (mem_thru.1 hM).2
    · rw [hc_Ccp M hMCcp] at hMc; have := hcolOf_range _ (hcp_col M hMCcp).1; have := congrArg Fin.val hMc; dsimp at this; omega
    · rw [hc_pair y hy] at hMc; have := hcolOf_range y hy; have := congrArg Fin.val hMc; dsimp at this; omega
    · rw [hc_Hrem M hMrem] at hMc; have := (c6 M).isLt; have := congrArg Fin.val hMc; dsimp at this; omega
  have hex_pm : ∃ pm : P → P, (∀ a ∈ Unused F L, pm a ∉ L) ∧
      (∀ a ∈ Unused F L, ∀ b ∈ Unused F L, pm a = pm b → a = b) ∧
      (∀ a ∈ Unused F L, (12 : Fin 13) ∉ cols F L c0 (pm a)) ∧
      (∀ a ∈ Unused F L, (thru (Anc F L) (pm a)).card + o F L (pm a) = 6 → (0 : Fin 13) ∈ cols F L c0 (pm a)) := by
    by_cases hu0 : u F L = 0
    · have hE : Unused F L = ∅ := card_eq_zero.1 (by rw [unused_card_eq_u h6, hu0])
      exact ⟨id, fun a ha => absurd (hE ▸ ha) (notMem_empty _), fun a ha => absurd (hE ▸ ha) (notMem_empty _),
        fun a ha => absurd (hE ▸ ha) (notMem_empty _), fun a ha => absurd (hE ▸ ha) (notMem_empty _)⟩
    · refine exists_pm_of_good_set h6 c0 12 ((univ \ L).filter (fun x =>
        (∀ N ∈ Cg, x ∉ N) ∧ (x ∈ D6 F L → x = xStar ∨ x = y1 ∨ ∃ M ∈ M0, x ∈ M)))
        (filter_subset _ _) (hGpm_card (by omega))
        (fun x hx => hno12_of x (mem_filter.1 hx).2.1)
        (fun x hx hd => hcol0_of x (mem_sdiff.1 (mem_filter.1 hx).1).2 ((mem_filter.1 hx).2.2 (mem_filter.2 ⟨(mem_filter.1 hx).1, hd⟩)))
  obtain ⟨pm, hpmX, hpminj, hG1, hG2⟩ := hex_pm
  refine colorable_of_assemble6 g hL h6 c0 hc_L hproper 12 (by decide) pm hpmX hpminj hG1 hG2 ?_ ?_
  · intro hu_ne x hxL hd6
    have hu_pos : 0 < u F L := by rw [← unused_card_eq_u h6]; exact card_pos.2 hu_ne
    rcases hD6_cov hu_pos x (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hxL⟩, hd6⟩) with h0 | h0 | h0 | ⟨N, hNCg, hxN⟩
    · exact Or.inl (hcol0_of x hxL (Or.inl h0))
    · exact Or.inl (hcol0_of x hxL (Or.inr (Or.inl h0)))
    · exact Or.inl (hcol0_of x hxL (Or.inr (Or.inr h0)))
    · exact Or.inr (mem_image.2 ⟨N, mem_thru.2 ⟨(mem_filter.1 (mem_sdiff.1 (hCg_sub hNCg)).1).1, hxN⟩, hc_Cg N hNCg⟩)
  · intro a haL hra1 x hxL haxF
    have h0a : (0 : Fin 13) ∈ cols F L c0 a := mem_image.2 ⟨L, mem_thru.2 ⟨mem_filter.2 ⟨hL, Or.inl rfl⟩, haL⟩, hc_L⟩
    have hra3 := hr_le3 a haL
    have ho_le5 : o F L x ≤ 5 := by
      have hb := outside_budget g hxL; rw [card_outside_seven h6] at hb
      have hne6 : o F L x ≠ 6 := fun h => absurd (card_pos.2 ⟨x, mem_s6.2 ⟨hxL, h⟩⟩) (by omega)
      omega
    by_cases hxx : x = xStar
    · rw [hxx, ho5]
      have haa0 : a ≠ a0 := fun h => not_pair g hMstar ha0L hxStarL (mem_insert_self _ _)
        (mem_insert_of_mem (mem_insert_self _ _)) (h ▸ hxx ▸ haxF)
      have h0in : (0 : Fin 13) ∈ cols F L c0 a ∩ cols F L c0 xStar := mem_inter.2 ⟨h0a, hcol0_of xStar hxStarL (Or.inl rfl)⟩
      by_cases hr3 : r F L a = 3
      · obtain ⟨Mc, hMcC, hMca⟩ := hcp_R3y a (mem_filter.2 ⟨mem_erase.2 ⟨haa0, haL⟩, hr3⟩)
        have hcy := (hcp_col Mc hMcC).1
        have hca : c0 Mc ∈ cols F L c0 a := mem_image.2 ⟨Mc, mem_thru.2 ⟨(mem_filter.1 (hCcp_HY Mc hMcC)).1, (mem_thru.1 hMca).2⟩, rfl⟩
        have hcx : c0 Mc ∈ cols F L c0 xStar := mem_image.2 ⟨{xStar, cpCol Mc}, mem_thru.2 ⟨out_subset_hp g (hpair_out _ (mem_of_mem_erase hcy)), mem_insert_self _ _⟩,
          by rw [hc_pair _ hcy, hc_Ccp Mc hMcC]⟩
        have hne0 : c0 Mc ≠ 0 := fun h => by
          rw [hc_Ccp Mc hMcC] at h; have := hcolOf_range _ hcy; have := congrArg Fin.val h; dsimp at this; omega
        have h2 : 2 ≤ (cols F L c0 a ∩ cols F L c0 xStar).card := by
          rw [← card_pair hne0.symm]; apply card_le_card; intro z hz
          rcases mem_insert.1 hz with rfl | hz; exact h0in; rw [mem_singleton.1 hz]; exact mem_inter.2 ⟨hca, hcx⟩
        omega
      · have : 1 ≤ (cols F L c0 a ∩ cols F L c0 xStar).card := card_pos.2 ⟨0, h0in⟩; omega
    · have hxY : x ∈ Y := mem_erase.2 ⟨hxx, mem_sdiff.2 ⟨mem_univ _, hxL⟩⟩
      by_cases hsum6 : r F L a + o F L x ≤ 6
      · omega
      · have h0x : (0 : Fin 13) ∈ cols F L c0 x := by
          rcases hM0_pi a haL hra1 x hxY haxF (by omega) with h | h
          · exact hcol0_of x hxL (Or.inr (Or.inl h))
          · exact hcol0_of x hxL (Or.inr (Or.inr h))
        have h0in : (0 : Fin 13) ∈ cols F L c0 a ∩ cols F L c0 x := mem_inter.2 ⟨h0a, h0x⟩
        by_cases hsum7 : r F L a + o F L x ≤ 7
        · have : 1 ≤ (cols F L c0 a ∩ cols F L c0 x).card := card_pos.2 ⟨0, h0in⟩; omega
        · have hr3 : r F L a = 3 := by omega
          have ho5x : o F L x = 5 := by omega
          have haa0 : a = a0 := by
            by_contra hne
            obtain ⟨hEqY, _, _⟩ := type2a_r3_partition g hL h6 hxStarL ha0L hMstar hthruX haL hne hr3
            change _ = Y at hEqY
            obtain ⟨M, hMa, hxM⟩ := mem_biUnion.1 (hEqY.symm ▸ hxY)
            exact not_pair g (mem_thru.1 hMa).1 haL hxL (mem_thru.1 hMa).2 (mem_sdiff.1 hxM).1 haxF
          rw [haa0] at hr3 haxF h0in h0a ⊢
          obtain ⟨Mc, hMcC, hMca, hMcCol⟩ := hcp_x1 x hxY hr3 ho5x haxF
          have hcy := hMcCol ▸ (hcp_col Mc hMcC).1
          have hca : c0 Mc ∈ cols F L c0 a0 := mem_image.2 ⟨Mc, mem_thru.2 ⟨(mem_filter.1 (hCcp_HY Mc hMcC)).1, (mem_thru.1 hMca).2⟩, rfl⟩
          have hcx : c0 Mc ∈ cols F L c0 x := mem_image.2 ⟨{xStar, x}, mem_thru.2 ⟨out_subset_hp g (hpair_out x (mem_of_mem_erase hcy)), mem_insert_of_mem (mem_singleton_self _)⟩,
            by rw [hc_pair x hcy, hc_Ccp Mc hMcC, hMcCol]⟩
          have hne0 : c0 Mc ≠ 0 := fun h => by
            rw [hc_Ccp Mc hMcC, hMcCol] at h; have := hcolOf_range x hcy; have := congrArg Fin.val h; dsimp at this; omega
          have h2 : 2 ≤ (cols F L c0 a0 ∩ cols F L c0 x).card := by
            rw [← card_pair hne0.symm]; apply card_le_card; intro z hz
            rcases mem_insert.1 hz with rfl | hz; exact h0in; rw [mem_singleton.1 hz]; exact mem_inter.2 ⟨hca, hcx⟩
          omega

/-! ## 3. Kopie-constructie die willekeurige ankerdisjuncte `Cg` ontwijkt -/

private theorem type2a_copies_avoid_cg {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {xStar y0 a0 : P} (hxStarL : xStar ∉ L) (hy0L : y0 ∉ L) (hxy0 : xStar ≠ y0) (ha0L : a0 ∈ L)
    (hMstar : ({a0, xStar, y0} : Line) ∈ Anc F L) (hthruX : thru (Anc F L) xStar = {{a0, xStar, y0}})
    (y1 : P) (hy1 : y1 ∈ ((univ \ L).erase xStar).erase y0)
    (hR3y_le4 : ((L.erase a0).filter (fun a => r F L a = 3)).card ≤ 4)
    (hx1_not_y1 : ∀ x ∈ (univ \ L).erase xStar, r F L a0 = 3 → o F L x = 5 → ({a0, x} : Line) ∈ F → x ≠ y1)
    (Cg : Finset Line) (hCg_pd : ∀ A ∈ Cg, ∀ B ∈ Cg, A ≠ B → Disjoint A B) :
    let Y := (univ \ L).erase xStar
    let rem4 := (Y.erase y0).erase y1
    let R3y := (L.erase a0).filter (fun a => r F L a = 3)
    ∃ (Ccp : Finset Line) (cpCol : Line → P),
      Ccp ⊆ (Anc F L).erase {a0, xStar, y0} ∧
      Disjoint Ccp Cg ∧
      (∀ M ∈ Ccp, cpCol M ∈ rem4 ∧ cpCol M ∉ M) ∧
      (∀ M ∈ Ccp, ∀ N ∈ Ccp, M ≠ N → cpCol M = cpCol N → Disjoint M N) ∧
      (∀ a ∈ R3y, ∃ M ∈ Ccp, M ∈ thru (Anc F L) a) ∧
      (∀ x ∈ Y, r F L a0 = 3 → o F L x = 5 → ({a0, x} : Line) ∈ F →
        ∃ M ∈ Ccp, M ∈ thru (Anc F L) a0 ∧ cpCol M = x) := by
  classical
  let Y := (univ \ L).erase xStar
  let Mstar : Line := {a0, xStar, y0}
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hxStarL⟩), card_outside_seven h6]
  have hy0Y : y0 ∈ Y := mem_erase.2 ⟨hxy0.symm, mem_sdiff.2 ⟨mem_univ _, hy0L⟩⟩
  let rem4 := (Y.erase y0).erase y1
  have hrem4_4 : rem4.card = 4 := by rw [card_erase_of_mem hy1, card_erase_of_mem hy0Y, hY6]
  let R3y := (L.erase a0).filter (fun a => r F L a = 3)
  change R3y.card ≤ 4 at hR3y_le4
  have hAnc_uniq : ∀ M ∈ Anc F L, ∀ a b : P, a ∈ L → b ∈ L → a ∈ M → b ∈ M → a = b := fun M hMA a b haL hbL haM hbM => by
    by_contra hne; exact (mem_filter.1 hMA).2.1 (g.eq (mem_filter.1 hMA).1 hL hne haM hbM haL hbL)
  have hR3y_pick : ∀ a ∈ R3y, ∀ c ∈ rem4, ∃ M ∈ thru (Anc F L) a, M ≠ Mstar ∧ c ∉ M ∧ M ∉ Cg := fun a ha c hc => by
    have haL := mem_of_mem_erase (mem_filter.1 ha).1; have haa0 := ne_of_mem_erase (mem_filter.1 ha).1
    obtain ⟨_, _, hpd⟩ := type2a_r3_partition g hL h6 hxStarL ha0L hMstar hthruX haL haa0 (mem_filter.1 ha).2
    have hhit_le1 : ((thru (Anc F L) a).filter (fun M => c ∈ M)).card ≤ 1 := by
      apply card_le_one.2; intro M1 h1 M2 h2; by_contra hne
      exact disjoint_left.1 (show Disjoint (M1 \ L) (M2 \ L) from hpd (mem_filter.1 h1).1 (mem_filter.1 h2).1 hne)
        (mem_sdiff.2 ⟨(mem_filter.1 h1).2, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hc)))).2⟩)
        (mem_sdiff.2 ⟨(mem_filter.1 h2).2, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hc)))).2⟩)
    have hcg_le1 : (thru (Anc F L) a ∩ Cg).card ≤ 1 := by
      apply card_le_one.2; intro M1 h1 M2 h2; by_contra hne
      exact disjoint_left.1 (hCg_pd M1 (mem_inter.1 h1).2 M2 (mem_inter.1 h2).2 hne) (mem_thru.1 (mem_inter.1 h1).1).2 (mem_thru.1 (mem_inter.1 h2).1).2
    have hbad : ((thru (Anc F L) a).filter (fun M => c ∈ M) ∪ (thru (Anc F L) a ∩ Cg)).card ≤ 2 :=
      (card_union_le _ _).trans (Nat.add_le_add hhit_le1 hcg_le1)
    have h3 : (thru (Anc F L) a).card = 3 := (mem_filter.1 ha).2
    obtain ⟨M, hMS⟩ := card_pos.1 (by
      have := card_sdiff_add_card_inter (thru (Anc F L) a) ((thru (Anc F L) a).filter (fun M => c ∈ M) ∪ (thru (Anc F L) a ∩ Cg))
      have := card_le_card (inter_subset_right (s₁ := thru (Anc F L) a) (s₂ := (thru (Anc F L) a).filter (fun M => c ∈ M) ∪ (thru (Anc F L) a ∩ Cg)))
      omega : 0 < (thru (Anc F L) a \ ((thru (Anc F L) a).filter (fun M => c ∈ M) ∪ (thru (Anc F L) a ∩ Cg))).card)
    obtain ⟨hMa, hnot⟩ := mem_sdiff.1 hMS
    exact ⟨M, hMa, fun h => haa0 (hAnc_uniq Mstar hMstar a a0 haL ha0L (h ▸ (mem_thru.1 hMa).2) (mem_insert_self _ _)),
      fun hcM => hnot (mem_union_left _ (mem_filter.2 ⟨hMa, hcM⟩)),
      fun hMCg => hnot (mem_union_right _ (mem_inter.2 ⟨hMa, hMCg⟩))⟩
  by_cases hex1 : ∃ x1 ∈ Y, r F L a0 = 3 ∧ o F L x1 = 5 ∧ ({a0, x1} : Line) ∈ F
  · obtain ⟨x1, hx1Y, hra03, ho5x1, ha0x1F⟩ := hex1
    -- x1 is uniek (want gstar dekt 4 van 5 punten van Y.erase y0), en R3y.card ≤ 1 (want deg_Anc(x1) ≤ 1)!
    have hx1_ne_y0 : x1 ≠ y0 := fun h => not_pair g hMstar ha0L hy0L (mem_insert_self _ _)
      (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) (h ▸ ha0x1F)
    have hx1_rem4 : x1 ∈ rem4 := mem_erase.2 ⟨hx1_not_y1 x1 hx1Y hra03 ho5x1 ha0x1F, mem_erase.2 ⟨hx1_ne_y0, hx1Y⟩⟩
    have hR3y_le1 : R3y.card ≤ 1 := by
      have hdeg1 : (thru (Anc F L) x1).card ≤ 1 := by
        have hb := outside_budget g (mem_sdiff.1 (mem_of_mem_erase hx1Y)).2; rw [card_outside_seven h6] at hb; omega
      have hle : R3y.card ≤ (thru (Anc F L) x1).card := by
        refine countVia R3y (thru (Anc F L) x1) (fun a M => M ∈ thru (Anc F L) a) ?_ ?_
        · intro a ha; obtain ⟨hEqY, _, _⟩ := type2a_r3_partition g hL h6 hxStarL ha0L hMstar hthruX
            (mem_of_mem_erase (mem_filter.1 ha).1) (ne_of_mem_erase (mem_filter.1 ha).1) (mem_filter.1 ha).2
          change _ = Y at hEqY
          obtain ⟨M, hMa, hxM⟩ := mem_biUnion.1 (hEqY.symm ▸ hx1Y)
          exact ⟨M, mem_thru.2 ⟨(mem_thru.1 hMa).1, (mem_sdiff.1 hxM).1⟩, hMa⟩
        · intro a1 h1 a2 h2 M _ hM1 hM2
          exact hAnc_uniq M (mem_thru.1 hM1).1 a1 a2 (mem_of_mem_erase (mem_filter.1 h1).1) (mem_of_mem_erase (mem_filter.1 h2).1)
            (mem_thru.1 hM1).2 (mem_thru.1 hM2).2
      omega
    have hx1_uniq : ∀ x ∈ Y, ({a0, x} : Line) ∈ F → x = x1 := fun x hx haxF => by
      let gs := (thru (Anc F L) a0).erase Mstar
      have hMin : Mstar ∈ thru (Anc F L) a0 := mem_thru.2 ⟨hMstar, mem_insert_self _ _⟩
      have hgs2 : gs.card = 2 := by rw [card_erase_of_mem hMin]; unfold r at hra03; omega
      have hpd : (gs : Set Line).PairwiseDisjoint (fun M => M \ L) := fun M hM N hN hne => by
        rw [Function.onFun, disjoint_left]; intro z hz1 hz2
        exact hne (g.eq (mem_filter.1 (mem_thru.1 (mem_of_mem_erase hM)).1).1 (mem_filter.1 (mem_thru.1 (mem_of_mem_erase hN)).1).1
          (fun (h : z = a0) => (mem_sdiff.1 hz1).2 (by rw [h]; exact ha0L)) (mem_sdiff.1 hz1).1 (mem_thru.1 (mem_of_mem_erase hM)).2
          (mem_sdiff.1 hz2).1 (mem_thru.1 (mem_of_mem_erase hN)).2)
      obtain ⟨_, hgstar_sub⟩ := type2a_r_le3 g hL h6 hxStarL hy0L hxy0 ha0L hMstar hthruX
      have hcov_ge4 : 4 ≤ (gs.biUnion (fun M => M \ L)).card := by
        rw [card_biUnion hpd]
        have hs := card_nsmul_le_sum gs (fun M => (M \ L).card) 2 fun M hM => two_sdiff g (mem_union_left _ (mem_thru.1 (mem_of_mem_erase hM)).1)
        change gs.card * 2 ≤ _ at hs; omega
      have hsub5 : gs.biUnion (fun M => M \ L) ⊆ Y.erase y0 := fun z hz => by
        obtain ⟨M, hM, hzM⟩ := mem_biUnion.1 hz; exact hgstar_sub M hM hzM
      have hdiff_le1 : ((Y.erase y0) \ gs.biUnion (fun M => M \ L)).card ≤ 1 := by
        rw [card_sdiff_of_subset hsub5, card_erase_of_mem hy0Y, hY6]; omega
      have hnotcov : ∀ z ∈ Y, ({a0, z} : Line) ∈ F → z ∈ (Y.erase y0) \ gs.biUnion (fun M => M \ L) := fun z hz haz => by
        have hzy0 : z ≠ y0 := fun h => not_pair g hMstar ha0L hy0L (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) (h ▸ haz)
        refine mem_sdiff.2 ⟨mem_erase.2 ⟨hzy0, hz⟩, fun h => ?_⟩
        obtain ⟨M, hM, hzM⟩ := mem_biUnion.1 h
        exact not_pair g (mem_thru.1 (mem_of_mem_erase hM)).1 ha0L (mem_sdiff.1 (mem_of_mem_erase hz)).2 (mem_thru.1 (mem_of_mem_erase hM)).2 (mem_sdiff.1 hzM).1 haz
      exact card_le_one.1 hdiff_le1 x (hnotcov x hx haxF) x1 (hnotcov x1 hx1Y ha0x1F)
    -- Kies 1 lijn M0 ∈ gstar buiten Cg (2 lijnen in gstar, max 1 in Cg)!
    let gs := (thru (Anc F L) a0).erase Mstar
    have hMin : Mstar ∈ thru (Anc F L) a0 := mem_thru.2 ⟨hMstar, mem_insert_self _ _⟩
    have hgs2 : gs.card = 2 := by rw [card_erase_of_mem hMin]; unfold r at hra03; omega
    have hgs_cg_le1 : (gs ∩ Cg).card ≤ 1 := by
      apply card_le_one.2; intro M1 h1 M2 h2; by_contra hne
      exact disjoint_left.1 (hCg_pd M1 (mem_inter.1 h1).2 M2 (mem_inter.1 h2).2 hne)
        (mem_thru.1 (mem_of_mem_erase (mem_inter.1 h1).1)).2 (mem_thru.1 (mem_of_mem_erase (mem_inter.1 h2).1)).2
    obtain ⟨Mg, hMgS⟩ := card_pos.1 (by
      have := card_sdiff_add_card_inter gs Cg; have := card_le_card (inter_subset_right (s₁ := gs) (s₂ := Cg)); omega : 0 < (gs \ Cg).card)
    obtain ⟨hMggs, hMgnotCg⟩ := mem_sdiff.1 hMgS
    have hMg_notx1 : x1 ∉ Mg := fun hx1M =>
      not_pair g (mem_thru.1 (mem_of_mem_erase hMggs)).1 ha0L (mem_sdiff.1 (mem_of_mem_erase hx1Y)).2
        (mem_thru.1 (mem_of_mem_erase hMggs)).2 hx1M ha0x1F
    by_cases hR3_0 : R3y.card = 0
    · refine ⟨{Mg}, fun _ => x1,
        singleton_subset_iff.2 (mem_erase.2 ⟨ne_of_mem_erase hMggs, (mem_thru.1 (mem_of_mem_erase hMggs)).1⟩),
        disjoint_singleton_left.2 hMgnotCg,
        fun M hM => ⟨hx1_rem4, (mem_singleton.1 hM) ▸ hMg_notx1⟩,
        fun M hM N hN hne _ => absurd ((mem_singleton.1 hM).trans (mem_singleton.1 hN).symm) hne,
        fun a ha => by have : 0 < R3y.card := card_pos.2 ⟨a, ha⟩; omega,
        fun x hx _ _ haxF => ⟨Mg, mem_singleton_self _, mem_of_mem_erase hMggs, (hx1_uniq x hx haxF).symm⟩⟩
    · have hR3_1 : R3y.card = 1 := by omega
      obtain ⟨a1, ha1Eq⟩ := card_eq_one.1 hR3_1
      have ha1 : a1 ∈ R3y := ha1Eq ▸ mem_singleton_self a1
      obtain ⟨c1, hc1⟩ := card_pos.1 (by rw [card_erase_of_mem hx1_rem4, hrem4_4]; omega : 0 < (rem4.erase x1).card)
      obtain ⟨Ma, hMa1, hManeM, hc1notMa, hManotCg⟩ := hR3y_pick a1 ha1 c1 (mem_of_mem_erase hc1)
      have hMg_ne_Ma : Mg ≠ Ma := fun h => ne_of_mem_erase (mem_filter.1 ha1).1
        (hAnc_uniq Ma (mem_thru.1 hMa1).1 a1 a0 (mem_of_mem_erase (mem_filter.1 ha1).1) ha0L (mem_thru.1 hMa1).2 (h ▸ (mem_thru.1 (mem_of_mem_erase hMggs)).2))
      let cpCol (M : Line) : P := if M = Mg then x1 else c1
      refine ⟨{Mg, Ma}, cpCol,
        fun M hM => by
          rcases mem_insert.1 hM with rfl | hM
          · exact mem_erase.2 ⟨ne_of_mem_erase hMggs, (mem_thru.1 (mem_of_mem_erase hMggs)).1⟩
          · rw [mem_singleton.1 hM]; exact mem_erase.2 ⟨hManeM, (mem_thru.1 hMa1).1⟩,
        disjoint_left.2 fun M hM hMCg => by
          rcases mem_insert.1 hM with rfl | hM; exact hMgnotCg hMCg; exact hManotCg ((mem_singleton.1 hM) ▸ hMCg),
        fun M hM => by
          rcases mem_insert.1 hM with hM1 | hM
          · rw [hM1]; simp only [cpCol, ite_true]; exact ⟨hx1_rem4, hMg_notx1⟩
          · rw [mem_singleton.1 hM]; simp only [cpCol, ite_eq_right hMg_ne_Ma.symm]; exact ⟨mem_of_mem_erase hc1, hc1notMa⟩,
        fun M hM N hN hne hEq => by
          exfalso; rcases mem_insert.1 hM with h1 | h1 <;> rcases mem_insert.1 hN with h2 | h2
          · exact hne (h1.trans h2.symm)
          · rw [h1, mem_singleton.1 h2] at hEq; simp [cpCol, hMg_ne_Ma.symm] at hEq; exact ne_of_mem_erase hc1 hEq.symm
          · rw [mem_singleton.1 h1, h2] at hEq; simp [cpCol, hMg_ne_Ma.symm] at hEq; exact ne_of_mem_erase hc1 hEq
          · exact hne ((mem_singleton.1 h1).trans (mem_singleton.1 h2).symm),
        fun a ha => by have ha' : a ∈ R3y := ha; exact ⟨Ma, mem_insert_of_mem (mem_singleton_self _), (mem_singleton.1 (ha1Eq ▸ ha')) ▸ hMa1⟩,
        fun x hx _ _ haxF => ⟨Mg, mem_insert_self _ _, mem_of_mem_erase hMggs, by simp [cpCol, (hx1_uniq x hx haxF).symm]⟩⟩
  · -- Geen x1_copy: wijs R3y (≤ 4 ankers) injectief toe aan rem4!
    push Not at hex1
    obtain ⟨C4, hC4_sub, hC4_card⟩ := exists_subset_card_eq (show R3y.card ≤ rem4.card by omega)
    let e : ↥R3y ≃ ↥C4 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hC4_card])
    let fcol (a : P) : P := if h : a ∈ R3y then (e ⟨a, h⟩).val else y0
    have hfmem : ∀ a ∈ R3y, fcol a ∈ C4 := fun a ha => by simp only [fcol, dite_eq_left ha]; exact (e ⟨a, ha⟩).property
    have hfinj : ∀ a1 ∈ R3y, ∀ a2 ∈ R3y, fcol a1 = fcol a2 → a1 = a2 := fun a1 h1 a2 h2 hEq => by
      simp only [fcol, dite_eq_left h1, dite_eq_left h2] at hEq
      exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
    have hexL : ∀ a : P, ∃ M : Line, a ∈ R3y → M ∈ thru (Anc F L) a ∧ M ≠ Mstar ∧ fcol a ∉ M ∧ M ∉ Cg := fun a => by
      by_cases ha : a ∈ R3y
      · obtain ⟨M, h1, h2, h3, h4⟩ := hR3y_pick a ha (fcol a) (hC4_sub (hfmem a ha))
        exact ⟨M, fun _ => ⟨h1, h2, h3, h4⟩⟩
      · exact ⟨∅, fun h => absurd h ha⟩
    let fLine (a : P) : Line := Classical.choose (hexL a)
    have hfLine : ∀ a ∈ R3y, fLine a ∈ thru (Anc F L) a ∧ fLine a ≠ Mstar ∧ fcol a ∉ fLine a ∧ fLine a ∉ Cg :=
      fun a ha => Classical.choose_spec (hexL a) ha
    have hfL_inj : ∀ a1 ∈ R3y, ∀ a2 ∈ R3y, fLine a1 = fLine a2 → a1 = a2 := fun a1 h1 a2 h2 hEq =>
      hAnc_uniq _ (mem_thru.1 (hfLine a1 h1).1).1 a1 a2 (mem_of_mem_erase (mem_filter.1 h1).1)
        (mem_of_mem_erase (mem_filter.1 h2).1) (mem_thru.1 (hfLine a1 h1).1).2 (hEq ▸ (mem_thru.1 (hfLine a2 h2).1).2)
    let Ccp := R3y.image fLine
    let cpCol (M : Line) : P := if h : ∃ a ∈ R3y, M = fLine a then fcol (Classical.choose h) else y0
    have hcpCol_eq : ∀ a ∈ R3y, cpCol (fLine a) = fcol a := fun a ha => by
      have hex : ∃ a' ∈ R3y, fLine a = fLine a' := ⟨a, ha, rfl⟩
      simp only [cpCol, dite_eq_left hex]; rw [hfL_inj _ (Classical.choose_spec hex).1 a ha (Classical.choose_spec hex).2.symm]
    refine ⟨Ccp, cpCol,
      fun M hM => by obtain ⟨a, ha, rfl⟩ := mem_image.1 hM; exact mem_erase.2 ⟨(hfLine a ha).2.1, (mem_thru.1 (hfLine a ha).1).1⟩,
      disjoint_left.2 fun M hM hMCg => by obtain ⟨a, ha, rfl⟩ := mem_image.1 hM; exact (hfLine a ha).2.2.2 hMCg,
      fun M hM => by obtain ⟨a, ha, rfl⟩ := mem_image.1 hM; rw [hcpCol_eq a ha]; exact ⟨hC4_sub (hfmem a ha), (hfLine a ha).2.2.1⟩,
      fun M hM N hN hne hEq => by
        obtain ⟨a1, h1, rfl⟩ := mem_image.1 hM; obtain ⟨a2, h2, rfl⟩ := mem_image.1 hN
        rw [hcpCol_eq a1 h1, hcpCol_eq a2 h2] at hEq; exact absurd (congrArg fLine (hfinj a1 h1 a2 h2 hEq)) hne,
      fun a ha => ⟨fLine a, mem_image.2 ⟨a, ha, rfl⟩, (hfLine a ha).1⟩,
      fun x hx h3 h5 hax => absurd hax (hex1 x hx h3 h5)⟩

/-! ## 4. Geval `|R3y| = 5` (`u = 0`, 1-factorisatie van `K₆(Y)`) -/

private theorem type2a_r3y_eq5_colorable {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6) (hS6 : (S6 F L).card = 0)
    {xStar y0 a0 : P} (hxStarL : xStar ∉ L) (hy0L : y0 ∉ L) (hxy0 : xStar ≠ y0) (ha0L : a0 ∈ L)
    (hMstar : ({a0, xStar, y0} : Line) ∈ Anc F L) (ho5 : o F L xStar = 5)
    (hR3y5 : ((L.erase a0).filter (fun a => r F L a = 3)).card = 5) :
    EFL13Completion.Colorable F := by
  classical
  let Y := (univ \ L).erase xStar
  let Mstar : Line := {a0, xStar, y0}
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hxStarL⟩), card_outside_seven h6]
  have hy0Y : y0 ∈ Y := mem_erase.2 ⟨hxy0.symm, mem_sdiff.2 ⟨mem_univ _, hy0L⟩⟩
  let R3y := (L.erase a0).filter (fun a => r F L a = 3)
  change R3y.card = 5 at hR3y5
  obtain ⟨hthruX, _, _, _⟩ := type2a_xstar_struct g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5
  have hR3y_eq : R3y = L.erase a0 := eq_of_subset_of_card_le (filter_subset _ _) (by rw [hR3y5, card_erase_of_mem ha0L, h6])
  have hAnc_uniq : ∀ M ∈ Anc F L, ∀ a b : P, a ∈ L → b ∈ L → a ∈ M → b ∈ M → a = b := fun M hMA a b haL hbL haM hbM => by
    by_contra hne; exact (mem_filter.1 hMA).2.1 (g.eq (mem_filter.1 hMA).1 hL hne haM hbM haL hbL)
  -- Alle 15 paren in Y worden gedekt door R3y (want 5 * 3 = 15 disjuncte 2-lijnen in Y)!
  let AncR3 := R3y.biUnion (fun a => thru (Anc F L) a)
  have hpd_R3 : (R3y : Set P).PairwiseDisjoint (fun a => thru (Anc F L) a) := fun a1 h1 a2 h2 hne => by
    rw [Function.onFun, disjoint_left]; intro M hM1 hM2
    exact hne (hAnc_uniq M (mem_thru.1 hM1).1 a1 a2 (mem_of_mem_erase (mem_filter.1 h1).1)
      (mem_of_mem_erase (mem_filter.1 h2).1) (mem_thru.1 hM1).2 (mem_thru.1 hM2).2)
  have hAncR3_15 : AncR3.card = 15 := by
    rw [card_biUnion hpd_R3]
    have hc : ∑ a ∈ R3y, (thru (Anc F L) a).card = ∑ _a ∈ R3y, 3 := sum_congr rfl fun a ha => (mem_filter.1 ha).2
    rw [hc, sum_const, hR3y5]; rfl
  have hAncR3_2 : ∀ M ∈ AncR3, (M \ L).card = 2 ∧ M \ L ⊆ Y := fun M hM => by
    obtain ⟨a, ha, hMa⟩ := mem_biUnion.1 hM
    obtain ⟨hEqY, h2, _⟩ := type2a_r3_partition g hL h6 hxStarL ha0L hMstar hthruX (mem_of_mem_erase (mem_filter.1 ha).1) (ne_of_mem_erase (mem_filter.1 ha).1) (mem_filter.1 ha).2
    change _ = Y at hEqY
    exact ⟨h2 M hMa, fun z hz => hEqY ▸ mem_biUnion.2 ⟨M, hMa, hz⟩⟩
  have hAncR3_pairs : AncR3.image (fun M => M \ L) = Y.powersetCard 2 := eq_of_subset_of_card_le
    (fun e he => by obtain ⟨M, hM, rfl⟩ := mem_image.1 he; exact mem_powersetCard.2 ⟨(hAncR3_2 M hM).2, (hAncR3_2 M hM).1⟩)
    (by rw [card_image_of_injOn, hAncR3_15, card_powersetCard, hY6]; decide
        intro M1 h1 M2 h2 hEq
        obtain ⟨u, v, huv, h1e⟩ := card_eq_two.1 (hAncR3_2 M1 h1).1
        have h2e : M2 \ L = {u, v} := hEq.symm.trans h1e
        obtain ⟨a1, _, hM1a⟩ := mem_biUnion.1 h1; obtain ⟨a2, _, hM2a⟩ := mem_biUnion.1 h2
        exact g.eq (mem_filter.1 (mem_thru.1 hM1a).1).1 (mem_filter.1 (mem_thru.1 hM2a).1).1 huv
          (mem_sdiff.1 (h1e.symm ▸ mem_insert_self _ _)).1 (mem_sdiff.1 (h1e.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
          (mem_sdiff.1 (h2e.symm ▸ mem_insert_self _ _)).1 (mem_sdiff.1 (h2e.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1)
  have hu0 : u F L = 0 := by
    have hU : L.filter (fun a => 0 < r F L a) = L := eq_of_subset_of_card_le (filter_subset _ _) (by
      have hsub : L ⊆ L.filter (fun a => 0 < r F L a) := fun a haL => by
        by_cases haa0 : a = a0
        · rw [haa0]; exact mem_filter.2 ⟨ha0L, card_pos.2 ⟨Mstar, mem_thru.2 ⟨hMstar, mem_insert_self _ _⟩⟩⟩
        · have haR : a ∈ R3y := hR3y_eq.symm ▸ mem_erase.2 ⟨haa0, haL⟩
          exact mem_filter.2 ⟨haL, by have := (mem_filter.1 haR).2; omega⟩
      exact card_le_card hsub)
    unfold u; rw [hU, h6]
  -- Elk x ∈ Y heeft deg_Anc(x) ≥ 5 ⇒ o(x) ≤ 1 (dus r + o ≤ 3 + 1 = 4 ≤ 6 altijd)!
  have ho_le1 : ∀ x ∈ Y, o F L x ≤ 1 := fun x hx => by
    have h5 : 5 ≤ (thru (Anc F L) x).card := by
      have hge := countVia R3y (thru (Anc F L) x) (fun a M => M ∈ thru (Anc F L) a)
        (fun a ha => by
          obtain ⟨hEqY, _, _⟩ := type2a_r3_partition g hL h6 hxStarL ha0L hMstar hthruX (mem_of_mem_erase (mem_filter.1 ha).1) (ne_of_mem_erase (mem_filter.1 ha).1) (mem_filter.1 ha).2
          change _ = Y at hEqY
          obtain ⟨M, hMa, hxM⟩ := mem_biUnion.1 (hEqY.symm ▸ hx); exact ⟨M, mem_thru.2 ⟨(mem_thru.1 hMa).1, (mem_sdiff.1 hxM).1⟩, hMa⟩)
        (fun a1 h1 a2 h2 M _ hM1 hM2 => hAnc_uniq M (mem_thru.1 hM1).1 a1 a2 (mem_of_mem_erase (mem_filter.1 h1).1) (mem_of_mem_erase (mem_filter.1 h2).1)
          (mem_thru.1 hM1).2 (mem_thru.1 hM2).2)
      omega
    have hb := outside_budget g (mem_sdiff.1 (mem_of_mem_erase hx)).2; rw [card_outside_seven h6] at hb; omega
  obtain ⟨y1, hy1⟩ := card_pos.1 (by rw [card_erase_of_mem hy0Y, hY6]; omega : 0 < (Y.erase y0).card)
  let rem4 := (Y.erase y0).erase y1
  have hrem4_4 : rem4.card = 4 := by rw [card_erase_of_mem hy1, card_erase_of_mem hy0Y, hY6]
  obtain ⟨c0, hc0⟩ := card_pos.1 (by omega : 0 < rem4.card)
  obtain ⟨a1, ha1⟩ := card_pos.1 (by omega : 0 < R3y.card)
  -- In a1 ∈ R3y: e_c = {c0, r0}, e1 = {u, v}, e3 = {p, q}; dan ligt {r0, p} in een ANDER anker a2 ∈ R3y.erase a1 en is disjunct van e1!
  obtain ⟨hEqY1, h2_1, hpd1⟩ := type2a_r3_partition g hL h6 hxStarL ha0L hMstar hthruX
    (mem_of_mem_erase (mem_filter.1 ha1).1) (ne_of_mem_erase (mem_filter.1 ha1).1) (mem_filter.1 ha1).2
  change _ = Y at hEqY1
  have hc0Y : c0 ∈ Y := mem_of_mem_erase (mem_of_mem_erase hc0)
  obtain ⟨ec, heca1, hc0ec⟩ := mem_biUnion.1 (hEqY1.symm ▸ hc0Y)
  obtain ⟨r0, hrML, hrc0⟩ := exists_mem_ne (s := ec \ L) (by rw [h2_1 ec heca1]; omega) c0
  have hrY : r0 ∈ Y := hEqY1 ▸ mem_biUnion.2 ⟨ec, heca1, hrML⟩
  have h2rem : ((thru (Anc F L) a1).erase ec).card = 2 := by rw [card_erase_of_mem heca1]; have := (mem_filter.1 ha1).2; unfold r at this; omega
  obtain ⟨e1, e3, he13, he13Eq⟩ := card_eq_two.1 h2rem
  have he1a1 := mem_of_mem_erase (he13Eq ▸ mem_insert_self _ _)
  have he3a1 := mem_of_mem_erase (he13Eq ▸ mem_insert_of_mem (mem_singleton_self _))
  have he1ne_ec := ne_of_mem_erase (he13Eq ▸ mem_insert_self _ _)
  have he3ne_ec := ne_of_mem_erase (he13Eq ▸ mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨p, hpML⟩ := card_pos.1 (by rw [h2_1 e3 he3a1]; omega : 0 < (e3 \ L).card)
  have hpY : p ∈ Y := hEqY1 ▸ mem_biUnion.2 ⟨e3, he3a1, hpML⟩
  have hrp : r0 ≠ p := fun h => disjoint_left.1 (show Disjoint (ec \ L) (e3 \ L) from hpd1 heca1 he3a1 he3ne_ec.symm) hrML (h ▸ hpML)
  have hrp_in : ({r0, p} : Finset P) ∈ AncR3.image (fun M => M \ L) := hAncR3_pairs.symm ▸ mem_powersetCard.2
    ⟨fun z hz => by rcases mem_insert.1 hz with rfl | hz; exact hrY; rw [mem_singleton.1 hz]; exact hpY, card_pair hrp⟩
  obtain ⟨e2, he2R3, he2Eq⟩ := mem_image.1 hrp_in
  obtain ⟨a2, ha2, he2a2⟩ := mem_biUnion.1 he2R3
  have ha12 : a1 ≠ a2 := fun h => by
    have he2a1 : e2 ∈ thru (Anc F L) a1 := h ▸ he2a2
    have hEq_ec : e2 = ec := by
      by_contra hne; exact disjoint_left.1 (show Disjoint (e2 \ L) (ec \ L) from hpd1 he2a1 heca1 hne) (he2Eq.symm ▸ mem_insert_self _ _) hrML
    exact disjoint_left.1 (show Disjoint (ec \ L) (e3 \ L) from hpd1 heca1 he3a1 he3ne_ec.symm) (hEq_ec ▸ he2Eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)) hpML
  have hc0not1 : c0 ∉ e1 := fun h => disjoint_left.1 (show Disjoint (ec \ L) (e1 \ L) from hpd1 heca1 he1a1 he1ne_ec.symm) hc0ec (mem_sdiff.2 ⟨h, (mem_sdiff.1 hc0ec).2⟩)
  have hc0not2 : c0 ∉ e2 := fun h => by
    have : c0 ∈ ({r0, p} : Finset P) := he2Eq ▸ mem_sdiff.2 ⟨h, (mem_sdiff.1 hc0ec).2⟩
    rcases mem_insert.1 this with h' | h'; exact hrc0 h'.symm
    exact disjoint_left.1 (show Disjoint (ec \ L) (e3 \ L) from hpd1 heca1 he3a1 he3ne_ec.symm) hc0ec ((mem_singleton.1 h') ▸ hpML)
  have hdisj12 : Disjoint e1 e2 := disjoint_left.2 fun z hz1 hz2 => by
    by_cases hzL : z ∈ L
    · exact ha12 ((hAnc_uniq e1 (mem_thru.1 he1a1).1 z a1 hzL (mem_of_mem_erase (mem_filter.1 ha1).1) hz1 (mem_thru.1 he1a1).2).symm.trans
        (hAnc_uniq e2 (mem_thru.1 he2a2).1 z a2 hzL (mem_of_mem_erase (mem_filter.1 ha2).1) hz2 (mem_thru.1 he2a2).2))
    · have hz2' : z ∈ ({r0, p} : Finset P) := he2Eq ▸ mem_sdiff.2 ⟨hz2, hzL⟩
      rcases mem_insert.1 hz2' with rfl | h
      · exact disjoint_left.1 (show Disjoint (e1 \ L) (ec \ L) from hpd1 he1a1 heca1 he1ne_ec) (mem_sdiff.2 ⟨hz1, hzL⟩) hrML
      · exact disjoint_left.1 (show Disjoint (e1 \ L) (e3 \ L) from hpd1 he1a1 he3a1 he13) (mem_sdiff.2 ⟨hz1, hzL⟩) ((mem_singleton.1 h) ▸ hpML)
  let R3r := (R3y.erase a1).erase a2; let C3 := rem4.erase c0
  have hcard3 : R3r.card = C3.card := by
    rw [card_erase_of_mem (mem_erase.2 ⟨ha12.symm, ha2⟩), card_erase_of_mem ha1, hR3y5, card_erase_of_mem hc0, hrem4_4]
  let e : ↥R3r ≃ ↥C3 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard3])
  let fcol (a : P) : P := if h : a ∈ R3r then (e ⟨a, h⟩).val else y0
  have hfmem : ∀ a ∈ R3r, fcol a ∈ C3 := fun a ha => by simp only [fcol, dite_eq_left ha]; exact (e ⟨a, ha⟩).property
  have hfinj : ∀ x ∈ R3r, ∀ y ∈ R3r, fcol x = fcol y → x = y := fun x hx y hy hEq => by
    simp only [fcol, dite_eq_left hx, dite_eq_left hy] at hEq; exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
  have hexL : ∀ a : P, ∃ M : Line, a ∈ R3r → M ∈ thru (Anc F L) a ∧ fcol a ∉ M := fun a => by
    by_cases ha : a ∈ R3r
    · have haR := mem_of_mem_erase (mem_of_mem_erase ha)
      obtain ⟨_, _, hpd⟩ := type2a_r3_partition g hL h6 hxStarL ha0L hMstar hthruX (mem_of_mem_erase (mem_filter.1 haR).1) (ne_of_mem_erase (mem_filter.1 haR).1) (mem_filter.1 haR).2
      obtain ⟨M1, h1, M2, h2, hne⟩ := one_lt_card.1 (by have := (mem_filter.1 haR).2; unfold r at this; omega : 1 < (thru (Anc F L) a).card)
      by_cases hc1 : fcol a ∈ M1
      · exact ⟨M2, fun _ => ⟨h2, fun hc2 => disjoint_left.1 (show Disjoint (M1 \ L) (M2 \ L) from hpd h1 h2 hne)
          (mem_sdiff.2 ⟨hc1, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (hfmem a ha)))))).2⟩)
          (mem_sdiff.2 ⟨hc2, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (hfmem a ha)))))).2⟩)⟩⟩
      · exact ⟨M1, fun _ => ⟨h1, hc1⟩⟩
    · exact ⟨∅, fun h => absurd h ha⟩
  let fLine (a : P) : Line := Classical.choose (hexL a)
  have hfLine : ∀ a ∈ R3r, fLine a ∈ thru (Anc F L) a ∧ fcol a ∉ fLine a := fun a ha => Classical.choose_spec (hexL a) ha
  have hne_Mstar : ∀ a ∈ R3y, ∀ M ∈ thru (Anc F L) a, M ≠ Mstar := fun a ha M hMa h => ne_of_mem_erase (mem_filter.1 ha).1
    (hAnc_uniq Mstar hMstar a a0 (mem_of_mem_erase (mem_filter.1 ha).1) ha0L (h ▸ (mem_thru.1 hMa).2) (mem_insert_self _ _))
  have hfL_inj : ∀ x ∈ R3r, ∀ y ∈ R3r, fLine x = fLine y → x = y := fun x hx y hy hEq =>
    hAnc_uniq _ (mem_thru.1 (hfLine x hx).1).1 x y (mem_of_mem_erase (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hx))).1)
      (mem_of_mem_erase (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hy))).1) (mem_thru.1 (hfLine x hx).1).2 (hEq ▸ (mem_thru.1 (hfLine y hy).1).2)
  have hfL_ne12 : ∀ a ∈ R3r, fLine a ≠ e1 ∧ fLine a ≠ e2 := fun a ha =>
    ⟨fun h => ne_of_mem_erase (mem_of_mem_erase ha) (hAnc_uniq e1 (mem_thru.1 he1a1).1 a a1
        (mem_of_mem_erase (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase ha))).1) (mem_of_mem_erase (mem_filter.1 ha1).1)
        (h ▸ (mem_thru.1 (hfLine a ha).1).2) (mem_thru.1 he1a1).2),
     fun h => ne_of_mem_erase ha (hAnc_uniq e2 (mem_thru.1 he2a2).1 a a2
        (mem_of_mem_erase (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase ha))).1) (mem_of_mem_erase (mem_filter.1 ha2).1)
        (h ▸ (mem_thru.1 (hfLine a ha).1).2) (mem_thru.1 he2a2).2)⟩
  let Ccp := insert e1 (insert e2 (R3r.image fLine))
  let cpCol (M : Line) : P := if M = e1 ∨ M = e2 then c0 else if h : ∃ a ∈ R3r, M = fLine a then fcol (Classical.choose h) else y0
  have hc_e1 : cpCol e1 = c0 := by simp [cpCol]
  have hc_e2 : cpCol e2 = c0 := by simp [cpCol]
  have hc_a : ∀ a ∈ R3r, cpCol (fLine a) = fcol a := fun a ha => by
    have hex : ∃ a' ∈ R3r, fLine a = fLine a' := ⟨a, ha, rfl⟩
    simp only [cpCol, ite_eq_right (show ¬ (fLine a = e1 ∨ fLine a = e2) by rintro (h | h); exact (hfL_ne12 a ha).1 h; exact (hfL_ne12 a ha).2 h),
      dite_eq_left hex]
    rw [hfL_inj _ (Classical.choose_spec hex).1 a ha (Classical.choose_spec hex).2.symm]
  refine build_2a g hL h6 hS6 hxStarL hy0L hxy0 ha0L hMstar ho5 y1 hy1 ∅ (empty_subset _)
    (fun _ h => absurd h (notMem_empty _)) (fun _ h => absurd h (notMem_empty _))
    (fun a haL _ x hxY _ hgt => by have := (type2a_r_le3 g hL h6 hxStarL hy0L hxy0 ha0L hMstar hthruX).1 a haL; have := ho_le1 x hxY; omega)
    ∅ (empty_subset _) (fun _ h => absurd h (notMem_empty _)) Ccp cpCol
    (fun M hM => by
      rcases mem_insert.1 hM with hM1 | hM; rw [hM1]; exact mem_erase.2 ⟨hne_Mstar a1 ha1 e1 he1a1, (mem_thru.1 he1a1).1⟩
      rcases mem_insert.1 hM with hM2 | hM; rw [hM2]; exact mem_erase.2 ⟨hne_Mstar a2 ha2 e2 he2a2, (mem_thru.1 he2a2).1⟩
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hM; exact mem_erase.2 ⟨hne_Mstar a (mem_of_mem_erase (mem_of_mem_erase ha)) _ (hfLine a ha).1, (mem_thru.1 (hfLine a ha).1).1⟩)
    (disjoint_empty_right _)
    (fun M hM => by
      rcases mem_insert.1 hM with hM1 | hM; · rw [hM1, hc_e1]; exact ⟨hc0, hc0not1⟩
      rcases mem_insert.1 hM with hM2 | hM; · rw [hM2, hc_e2]; exact ⟨hc0, hc0not2⟩
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hM; rw [hc_a a ha]; exact ⟨mem_of_mem_erase (hfmem a ha), (hfLine a ha).2⟩)
    (fun M hM N hN hne hEq => by
      rcases mem_insert.1 hM with hM1 | hM <;> rcases mem_insert.1 hN with hN1 | hN
      · exact absurd (hM1.trans hN1.symm) hne
      · rw [hM1] at hEq ⊢
        rcases mem_insert.1 hN with hN2 | hN; rw [hN2]; exact hdisj12
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hN; rw [hc_e1, hc_a a ha] at hEq; exact absurd hEq.symm (ne_of_mem_erase (hfmem a ha))
      · rw [hN1] at hEq ⊢
        rcases mem_insert.1 hM with hM2 | hM; rw [hM2]; exact hdisj12.symm
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hM; rw [hc_a a ha, hc_e1] at hEq; exact absurd hEq (ne_of_mem_erase (hfmem a ha))
      · rcases mem_insert.1 hM with hM2 | hM <;> rcases mem_insert.1 hN with hN2 | hN
        · exact absurd (hM2.trans hN2.symm) hne
        · rw [hM2] at hEq; obtain ⟨a, ha, rfl⟩ := mem_image.1 hN; rw [hc_e2, hc_a a ha] at hEq; exact absurd hEq.symm (ne_of_mem_erase (hfmem a ha))
        · rw [hN2] at hEq; obtain ⟨a, ha, rfl⟩ := mem_image.1 hM; rw [hc_a a ha, hc_e2] at hEq; exact absurd hEq (ne_of_mem_erase (hfmem a ha))
        · obtain ⟨x, hx, rfl⟩ := mem_image.1 hM; obtain ⟨y, hy, rfl⟩ := mem_image.1 hN
          rw [hc_a x hx, hc_a y hy] at hEq; exact absurd (congrArg fLine (hfinj x hx y hy hEq)) hne)
    (fun a ha => by
      by_cases h1 : a = a1; exact ⟨e1, mem_insert_self _ _, h1 ▸ he1a1⟩
      by_cases h2 : a = a2; exact ⟨e2, mem_insert_of_mem (mem_insert_self _ _), h2 ▸ he2a2⟩
      exact ⟨fLine a, mem_insert_of_mem (mem_insert_of_mem (mem_image.2 ⟨a, mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, ha⟩⟩, rfl⟩)),
        (hfLine a (mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, ha⟩⟩)).1⟩)
    (fun x hx _ ho5x _ => by have := ho_le1 x hx; omega) (fun h => by omega) (fun h => by omega)

/-! ## 5. Structuurhulplemma's en volledige sluiting `type2a_colorable` -/

private theorem type2a_d6y_le3_or_eq6 {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {xStar y0 a0 : P} (hxStarL : xStar ∉ L) (hy0L : y0 ∉ L) (hxy0 : xStar ≠ y0) (ha0L : a0 ∈ L)
    (hMstar : ({a0, xStar, y0} : Line) ∈ Anc F L) (ho5 : o F L xStar = 5) :
    ((D6 F L).erase xStar).card ≤ 3 ∨ (D6 F L).erase xStar = (univ \ L).erase xStar := by
  classical
  let Y := (univ \ L).erase xStar
  let D6Y := (D6 F L).erase xStar
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hxStarL⟩), card_outside_seven h6]
  have hD6Y_sub : D6Y ⊆ Y := erase_subset_erase xStar (filter_subset _ _)
  obtain ⟨_, hxD6, _, _⟩ := type2a_xstar_struct g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5
  by_cases hEq : D6Y = Y
  · exact Or.inr hEq
  · left
    have hpos : 0 < (Y \ D6Y).card := by
      by_contra h0; push Not at h0
      have hE : Y \ D6Y = ∅ := card_eq_zero.1 (by omega)
      exact hEq (Subset.antisymm hD6Y_sub fun z hz => by by_contra hnot; exact notMem_empty z (hE ▸ mem_sdiff.2 ⟨hz, hnot⟩))
    obtain ⟨z, hzS⟩ := card_pos.1 hpos
    obtain ⟨hzY, hznotD⟩ := mem_sdiff.1 hzS
    have hzL : z ∉ L := (mem_sdiff.1 (mem_of_mem_erase hzY)).2
    have hsum_lt6 : (thru (Anc F L) z).card + o F L z < 6 := by
      have hb := outside_budget g hzL; rw [card_outside_seven h6] at hb
      have hne6 : (thru (Anc F L) z).card + o F L z ≠ 6 := fun h =>
        hznotD (mem_erase.2 ⟨ne_of_mem_erase hzY, mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hzL⟩, h⟩⟩)
      omega
    let Sz := thru (Anc F L) z ∪ thru (Out F L) z
    have hdisjAO : Disjoint (thru (Anc F L) z) (thru (Out F L) z) :=
      anc_disjoint_out.mono (filter_subset _ _) (filter_subset _ _)
    have hSz_lt6 : Sz.card < 6 := by rw [card_union_of_disjoint hdisjAO]; unfold o at hsum_lt6; omega
    have hSz_hp : ∀ M ∈ Sz, M ∈ Hp F L ∧ M ≠ L ∧ z ∈ M := fun M hM => by
      rcases mem_union.1 hM with hA | hO
      · have hMA := (mem_thru.1 hA).1
        exact ⟨mem_filter.2 ⟨(mem_filter.1 hMA).1, Or.inr (two_sdiff g (mem_union_left _ hMA))⟩, (mem_filter.1 hMA).2.1, (mem_thru.1 hA).2⟩
      · have hMO := (mem_thru.1 hO).1; have h2 := two_sdiff g (mem_union_right _ hMO)
        exact ⟨out_subset_hp g hMO, fun h => by rw [h, sdiff_self] at h2; simp at h2, (mem_thru.1 hO).2⟩
    have hpd : (Sz : Set Line).PairwiseDisjoint (fun M => (M \ L).erase z) := fun M hM N hN hne => by
      rw [Function.onFun, disjoint_left]; intro w hw1 hw2
      exact hne (g.eq (mem_filter.1 (hSz_hp M hM).1).1 (mem_filter.1 (hSz_hp N hN).1).1
        (ne_of_mem_erase hw1).symm (hSz_hp M hM).2.2 (mem_sdiff.1 (mem_of_mem_erase hw1)).1
        (hSz_hp N hN).2.2 (mem_sdiff.1 (mem_of_mem_erase hw2)).1)
    have hcov : Sz.biUnion (fun M => (M \ L).erase z) = (univ \ L).erase z := by
      ext w; simp only [mem_biUnion, mem_erase, mem_sdiff, mem_univ, true_and]; constructor
      · rintro ⟨_, _, hwz, _, hwL⟩; exact ⟨hwz, hwL⟩
      · rintro ⟨hwz, hwL⟩
        obtain ⟨M, hMF, hzM, hwM⟩ := g.complete z w hwz.symm
        have hMne : M ≠ L := fun h => hzL (h ▸ hzM)
        have h2 : 2 ≤ (M \ L).card := by
          rw [← card_pair hwz.symm]; apply card_le_card; intro u hu
          rcases mem_insert.1 hu with rfl | hu; exact mem_sdiff.2 ⟨hzM, hzL⟩; rw [mem_singleton.1 hu]; exact mem_sdiff.2 ⟨hwM, hwL⟩
        have hMSz : M ∈ Sz := by
          rcases hp_cases (mem_filter.2 ⟨hMF, Or.inr h2⟩) with rfl | hA | hO
          · exact absurd rfl hMne
          · exact mem_union_left _ (mem_thru.2 ⟨hA, hzM⟩)
          · exact mem_union_right _ (mem_thru.2 ⟨hO, hzM⟩)
        exact ⟨M, hMSz, hwz, hwM, hwL⟩
    have hsum6 : ∑ M ∈ Sz, ((M \ L).erase z).card = 6 := by
      rw [← card_biUnion hpd, hcov, card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hzL⟩), card_outside_seven h6]
    have hexT : ∃ T ∈ Sz, 2 ≤ ((T \ L).erase z).card := by
      by_contra hno; push Not at hno
      have hle : ∑ M ∈ Sz, ((M \ L).erase z).card ≤ Sz.card := by
        have hs := sum_le_sum (s := Sz) fun M hM => show ((M \ L).erase z).card ≤ 1 by have := hno M hM; omega
        rw [sum_const] at hs; change _ ≤ Sz.card * 1 at hs; omega
      omega
    obtain ⟨T, hTSz, hT2⟩ := hexT
    have hT3 : 3 ≤ (T \ L).card := by rw [card_erase_of_mem (mem_sdiff.2 ⟨(hSz_hp T hTSz).2.2, hzL⟩)] at hT2; omega
    have hTsub : T \ L ⊆ Y \ D6Y := fun w hw => by
      have hwL := (mem_sdiff.1 hw).2
      have hwx : w ≠ xStar := fun h => by
        have h2 := d6_all_pairs g h6 hxD6 (hSz_hp T hTSz).1 (hSz_hp T hTSz).2.1 (h ▸ (mem_sdiff.1 hw).1); omega
      have hwnotD : w ∉ D6Y := fun hwD => by
        have h2 := d6_all_pairs g h6 (mem_of_mem_erase hwD) (hSz_hp T hTSz).1 (hSz_hp T hTSz).2.1 (mem_sdiff.1 hw).1; omega
      exact mem_sdiff.2 ⟨mem_erase.2 ⟨hwx, mem_sdiff.2 ⟨mem_univ _, hwL⟩⟩, hwnotD⟩
    have hle := (card_le_card hTsub).trans_eq (by rw [card_sdiff_of_subset hD6Y_sub, hY6])
    have hD6le6 : D6Y.card ≤ 6 := (card_le_card hD6Y_sub).trans_eq hY6
    change D6Y.card ≤ 3; omega

private theorem type2a_o5_props {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {xStar y0 a0 : P} (hxStarL : xStar ∉ L) (hy0L : y0 ∉ L) (hxy0 : xStar ≠ y0) (ha0L : a0 ∈ L)
    (hMstar : ({a0, xStar, y0} : Line) ∈ Anc F L) (ho5 : o F L xStar = 5)
    {a1 : P} (ha1 : a1 ∈ (L.erase a0).filter (fun a => r F L a = 3))
    {p : P} (hpY : p ∈ (univ \ L).erase xStar) (ho5p : o F L p = 5) :
    p ≠ y0 ∧ p ∈ D6 F L ∧
    (∃ Mp ∈ thru (Anc F L) a1, p ∈ Mp ∧ (Mp \ L).card = 2 ∧
      ∀ q ∈ (univ \ L).erase xStar, q ∉ Mp → ({p, q} : Line) ∈ (Out F L).filter (fun M => M \ L ⊆ (univ \ L).erase xStar)) := by
  classical
  let Y := (univ \ L).erase xStar
  let Mstar : Line := {a0, xStar, y0}
  obtain ⟨hthruX, _, _, _⟩ := type2a_xstar_struct g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5
  have ha1L := mem_of_mem_erase (mem_filter.1 ha1).1
  have ha1ne := ne_of_mem_erase (mem_filter.1 ha1).1
  obtain ⟨hEqY, h2, _⟩ := type2a_r3_partition g hL h6 hxStarL ha0L hMstar hthruX ha1L ha1ne (mem_filter.1 ha1).2
  obtain ⟨Mp, hMpa1, hpMp⟩ := mem_biUnion.1 (hEqY.symm ▸ hpY)
  have hpL : p ∉ L := (mem_sdiff.1 (mem_of_mem_erase hpY)).2
  have hb := outside_budget g hpL; rw [card_outside_seven h6] at hb
  have hMp_in : Mp ∈ thru (Anc F L) p := mem_thru.2 ⟨(mem_thru.1 hMpa1).1, (mem_sdiff.1 hpMp).1⟩
  have hA1 : (thru (Anc F L) p).card = 1 := by have := card_pos.2 ⟨Mp, hMp_in⟩; omega
  have hpy0 : p ≠ y0 := fun h => by
    have hMstar_in : Mstar ∈ thru (Anc F L) p := mem_thru.2 ⟨hMstar, h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩
    have hEq := card_le_one.1 (le_of_eq hA1) Mp hMp_in Mstar hMstar_in
    have ha1M : a1 ∈ Mstar := by rw [← hEq]; exact (mem_thru.1 hMpa1).2
    exact (mem_filter.1 hMstar).2.1 (g.eq (mem_filter.1 hMstar).1 hL ha1ne ha1M (mem_insert_self _ _) ha1L ha0L)
  have hpD6 : p ∈ D6 F L := mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hpL⟩, by omega⟩
  refine ⟨hpy0, hpD6, Mp, hMpa1, (mem_sdiff.1 hpMp).1, h2 Mp hMpa1, fun q hqY hqnot => ?_⟩
  have hqp : q ≠ p := fun h => hqnot (h ▸ (mem_sdiff.1 hpMp).1)
  obtain ⟨N, hNH, hNL, hNeq⟩ := d6_pair_line g h6 hpD6 (mem_sdiff.1 (mem_of_mem_erase hqY)).2 hqp.symm
  rcases hp_cases hNH with rfl | hA | hO
  · exact absurd rfl hNL
  · exfalso
    have hN_in : N ∈ thru (Anc F L) p := mem_thru.2 ⟨hA, (mem_sdiff.1 (hNeq.symm ▸ mem_insert_self _ _)).1⟩
    have hNMp := card_le_one.1 (le_of_eq hA1) N hN_in Mp hMp_in
    exact hqnot (hNMp ▸ (mem_sdiff.1 (hNeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1)
  · have hNp : N = {p, q} := by rw [← out_sdiff hO, hNeq]
    refine mem_filter.2 ⟨hNp ▸ hO, ?_⟩
    rw [← hNp, hNeq]; intro z hz; rcases mem_insert.1 hz with rfl | hz; exact hpY; rw [mem_singleton.1 hz]; exact hqY

private theorem type2a_o5_ge2_cover {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {xStar y0 a0 : P} (hxStarL : xStar ∉ L) (hy0L : y0 ∉ L) (hxy0 : xStar ≠ y0) (ha0L : a0 ∈ L)
    (hMstar : ({a0, xStar, y0} : Line) ∈ Anc F L) (ho5 : o F L xStar = 5)
    {a1 : P} (ha1 : a1 ∈ (L.erase a0).filter (fun a => r F L a = 3))
    (hge2 : 2 ≤ (((univ \ L).erase xStar).filter (fun p => o F L p = 5)).card) :
    let Y := (univ \ L).erase xStar
    let OutY := (Out F L).filter (fun M => M \ L ⊆ Y)
    r F L a0 ≤ 2 ∧
    ∃ y1 ∈ Y.erase y0, ∃ E1 ∈ OutY, ∃ E2 ∈ OutY,
      y1 ∉ E1 ∧ y1 ∉ E2 ∧ Disjoint E1 E2 ∧ insert y1 (E1 ∪ E2) = Y.erase y0 := by
  classical
  let Y := (univ \ L).erase xStar
  change 2 ≤ (Y.filter (fun p => o F L p = 5)).card at hge2
  let OutY := (Out F L).filter (fun M => M \ L ⊆ Y)
  let Mstar : Line := {a0, xStar, y0}
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hxStarL⟩), card_outside_seven h6]
  have hy0Y : y0 ∈ Y := mem_erase.2 ⟨hxy0.symm, mem_sdiff.2 ⟨mem_univ _, hy0L⟩⟩
  obtain ⟨hthruX, _, _, _⟩ := type2a_xstar_struct g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5
  obtain ⟨hr_le3, hgstar_sub⟩ := type2a_r_le3 g hL h6 hxStarL hy0L hxy0 ha0L hMstar hthruX
  have ha1L := mem_of_mem_erase (mem_filter.1 ha1).1
  have ha1ne := ne_of_mem_erase (mem_filter.1 ha1).1
  obtain ⟨hEqY, h2a1, hpda1⟩ := type2a_r3_partition g hL h6 hxStarL ha0L hMstar hthruX ha1L ha1ne (mem_filter.1 ha1).2
  change _ = Y at hEqY
  have hra0_le2 : r F L a0 ≤ 2 := by
    by_contra hgt
    have hra03 : r F L a0 = 3 := by have := hr_le3 a0 ha0L; omega
    let gs := (thru (Anc F L) a0).erase Mstar
    have hMin : Mstar ∈ thru (Anc F L) a0 := mem_thru.2 ⟨hMstar, mem_insert_self _ _⟩
    have hgs2 : gs.card = 2 := by rw [card_erase_of_mem hMin]; unfold r at hra03; omega
    have hpd : (gs : Set Line).PairwiseDisjoint (fun M => M \ L) := fun M hM N hN hne => by
      rw [Function.onFun, disjoint_left]; intro z hz1 hz2
      exact hne (g.eq (mem_filter.1 (mem_thru.1 (mem_of_mem_erase hM)).1).1 (mem_filter.1 (mem_thru.1 (mem_of_mem_erase hN)).1).1
        (fun (h : z = a0) => (mem_sdiff.1 hz1).2 (by rw [h]; exact ha0L))
        (mem_sdiff.1 hz1).1 (mem_thru.1 (mem_of_mem_erase hM)).2 (mem_sdiff.1 hz2).1 (mem_thru.1 (mem_of_mem_erase hN)).2)
    have hcov_ge4 : 4 ≤ (gs.biUnion (fun M => M \ L)).card := by
      rw [card_biUnion hpd]
      have hs := card_nsmul_le_sum gs (fun M => (M \ L).card) 2 fun M hM => two_sdiff g (mem_union_left _ (mem_thru.1 (mem_of_mem_erase hM)).1)
      change gs.card * 2 ≤ _ at hs; omega
    have hsub5 : gs.biUnion (fun M => M \ L) ⊆ Y.erase y0 := fun z hz => by obtain ⟨M, hM, hzM⟩ := mem_biUnion.1 hz; exact hgstar_sub M hM hzM
    have ho5_sub : Y.filter (fun p => o F L p = 5) ⊆ (Y.erase y0) \ gs.biUnion (fun M => M \ L) := fun p hp => by
      obtain ⟨hpY, ho5p⟩ := mem_filter.1 hp
      obtain ⟨hpy0, _, _, _, _, _⟩ := type2a_o5_props g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 hpY ho5p
      refine mem_sdiff.2 ⟨mem_erase.2 ⟨hpy0, hpY⟩, fun hcov => ?_⟩
      obtain ⟨Mg, hMg, hpMg⟩ := mem_biUnion.1 hcov
      obtain ⟨Ma1, hMa1, hpMa1⟩ := mem_biUnion.1 (hEqY.symm ▸ hpY)
      have hneM : Mg ≠ Ma1 := fun h => (mem_filter.1 (mem_thru.1 hMa1).1).2.1
        (g.eq (mem_filter.1 (mem_thru.1 hMa1).1).1 hL ha1ne (mem_thru.1 hMa1).2 (h ▸ (mem_thru.1 (mem_of_mem_erase hMg)).2) ha1L ha0L)
      have h2anc : 2 ≤ (thru (Anc F L) p).card := by
        rw [← card_pair hneM]; apply card_le_card; intro N hN
        rcases mem_insert.1 hN with rfl | hN
        · exact mem_thru.2 ⟨(mem_thru.1 (mem_of_mem_erase hMg)).1, (mem_sdiff.1 hpMg).1⟩
        · rw [mem_singleton.1 hN]; exact mem_thru.2 ⟨(mem_thru.1 hMa1).1, (mem_sdiff.1 hpMa1).1⟩
      have hb := outside_budget g (mem_sdiff.1 (mem_of_mem_erase hpY)).2; rw [card_outside_seven h6] at hb; omega
    have hle1 := (card_le_card ho5_sub).trans_eq (by rw [card_sdiff_of_subset hsub5, card_erase_of_mem hy0Y, hY6])
    omega
  refine ⟨hra0_le2, ?_⟩
  -- Splits thru (Anc F L) a1 in M0 = {y0, z0}, M1 = {p1, q1}, M2 = {p2, q2}:
  obtain ⟨M0, hM0a, hy0M0⟩ := mem_biUnion.1 (hEqY.symm ▸ hy0Y)
  obtain ⟨z0, hz0ML, hz0y0⟩ := exists_mem_ne (s := M0 \ L) (by rw [h2a1 M0 hM0a]; omega) y0
  have hz0Y : z0 ∈ Y := hEqY ▸ mem_biUnion.2 ⟨M0, hM0a, hz0ML⟩
  have hM0eq : M0 \ L = {y0, z0} := (eq_of_subset_of_card_le (fun z hz => by
    rcases mem_insert.1 hz with rfl | hz; exact hy0M0; rw [mem_singleton.1 hz]; exact hz0ML) (by rw [card_pair hz0y0.symm, h2a1 M0 hM0a])).symm
  have h2m : ((thru (Anc F L) a1).erase M0).card = 2 := by rw [card_erase_of_mem hM0a]; have := (mem_filter.1 ha1).2; unfold r at this; omega
  obtain ⟨M1, M2, hM12, hM12Eq⟩ := card_eq_two.1 h2m
  have hM1a := mem_of_mem_erase (hM12Eq ▸ mem_insert_self _ _)
  have hM2a := mem_of_mem_erase (hM12Eq ▸ mem_insert_of_mem (mem_singleton_self _))
  have hM1ne0 := ne_of_mem_erase (hM12Eq ▸ mem_insert_self _ _)
  have hM2ne0 := ne_of_mem_erase (hM12Eq ▸ mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨p1, q1, hpq1, hM1eq⟩ := card_eq_two.1 (h2a1 M1 hM1a)
  obtain ⟨p2, q2, hpq2, hM2eq⟩ := card_eq_two.1 (h2a1 M2 hM2a)
  have hp1Y : p1 ∈ Y := hEqY ▸ mem_biUnion.2 ⟨M1, hM1a, hM1eq.symm ▸ mem_insert_self _ _⟩
  have hq1Y : q1 ∈ Y := hEqY ▸ mem_biUnion.2 ⟨M1, hM1a, hM1eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)⟩
  have hp2Y : p2 ∈ Y := hEqY ▸ mem_biUnion.2 ⟨M2, hM2a, hM2eq.symm ▸ mem_insert_self _ _⟩
  have hq2Y : q2 ∈ Y := hEqY ▸ mem_biUnion.2 ⟨M2, hM2a, hM2eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)⟩
  have hd01 : Disjoint (M0 \ L) (M1 \ L) := hpda1 hM0a hM1a hM1ne0.symm
  have hd02 : Disjoint (M0 \ L) (M2 \ L) := hpda1 hM0a hM2a hM2ne0.symm
  have hd12 : Disjoint (M1 \ L) (M2 \ L) := hpda1 hM1a hM2a hM12
  have hY5_eq : Y.erase y0 = {z0, p1, q1, p2, q2} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; constructor
    · rintro ⟨hxy0', hxY⟩
      obtain ⟨M, hMa, hxM⟩ := mem_biUnion.1 (hEqY.symm ▸ hxY)
      by_cases h0 : M = M0
      · rcases mem_insert.1 (hM0eq ▸ h0 ▸ hxM) with h | h; exact absurd h hxy0'; exact Or.inl (mem_singleton.1 h)
      · rcases mem_insert.1 (hM12Eq ▸ mem_erase.2 ⟨h0, hMa⟩) with h1 | h2
        · rcases mem_insert.1 (hM1eq ▸ h1 ▸ hxM) with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl (mem_singleton.1 h)))
        · rcases mem_insert.1 (hM2eq ▸ (mem_singleton.1 h2) ▸ hxM) with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_singleton.1 h))))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨hz0y0, hz0Y⟩
      · exact ⟨fun h => disjoint_left.1 hd01 (hM0eq.symm ▸ mem_insert_self _ _) (h ▸ hM1eq.symm ▸ mem_insert_self _ _), hp1Y⟩
      · exact ⟨fun h => disjoint_left.1 hd01 (hM0eq.symm ▸ mem_insert_self _ _) (h ▸ hM1eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)), hq1Y⟩
      · exact ⟨fun h => disjoint_left.1 hd02 (hM0eq.symm ▸ mem_insert_self _ _) (h ▸ hM2eq.symm ▸ mem_insert_self _ _), hp2Y⟩
      · exact ⟨fun h => disjoint_left.1 hd02 (hM0eq.symm ▸ mem_insert_self _ _) (h ▸ hM2eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)), hq2Y⟩
  have h5_all : ∀ (a b c d e : P), ({a, b, c, d, e} : Finset P) = Y.erase y0 →
      ({b, c} : Line) ∈ OutY → ({d, e} : Line) ∈ OutY →
      ∃ y1 ∈ Y.erase y0, ∃ E1 ∈ OutY, ∃ E2 ∈ OutY, y1 ∉ E1 ∧ y1 ∉ E2 ∧ Disjoint E1 E2 ∧ insert y1 (E1 ∪ E2) = Y.erase y0 := by
    intro a b c d e hEq5 hbc hde
    have hcard5 : ({a, b, c, d, e} : Finset P).card = 5 := by rw [hEq5, card_erase_of_mem hy0Y, hY6]
    have hdisj : a ∉ ({b, c} : Finset P) ∧ a ∉ ({d, e} : Finset P) ∧ Disjoint ({b, c} : Finset P) {d, e} := by
      have ha_not : a ∉ ({b, c, d, e} : Finset P) := fun h => by
        rw [insert_eq_of_mem h] at hcard5
        have hle4 : ({b, c, d, e} : Finset P).card ≤ 4 :=
          (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1)
        omega
      have hbc_d : Disjoint ({b, c} : Finset P) {d, e} := by
        rw [disjoint_left]; intro z hz1 hz2
        have hu : ({b, c, d, e} : Finset P) = ({b, c} : Finset P) ∪ {d, e} := by
          ext w; simp only [mem_insert, mem_singleton, mem_union]; constructor
          · rintro (rfl | rfl | rfl | rfl) <;> simp
          · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
        have hle3 : (({b, c} : Finset P) ∪ {d, e}).card ≤ 3 := by
          have hi : 1 ≤ (({b, c} : Finset P) ∩ {d, e}).card := card_pos.2 ⟨z, mem_inter.2 ⟨hz1, hz2⟩⟩
          have h1 := card_union_add_card_inter ({b, c} : Finset P) {d, e}
          have hb2 : ({b, c} : Finset P).card ≤ 2 := (card_insert_le _ _).trans (by simp)
          have hd2 : ({d, e} : Finset P).card ≤ 2 := (card_insert_le _ _).trans (by simp)
          omega
        have h4 : ({b, c, d, e} : Finset P).card = 4 := by rw [card_insert_of_notMem ha_not] at hcard5; omega
        rw [hu] at h4; omega
      exact ⟨fun h => ha_not (by rcases mem_insert.1 h with rfl | h; exact mem_insert_self _ _; rw [mem_singleton.1 h]; exact mem_insert_of_mem (mem_insert_self _ _)),
        fun h => ha_not (by rcases mem_insert.1 h with rfl | h; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)); rw [mem_singleton.1 h]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))),
        hbc_d⟩
    refine ⟨a, hEq5 ▸ mem_insert_self _ _, {b, c}, hbc, {d, e}, hde, hdisj.1, hdisj.2.1, hdisj.2.2, ?_⟩
    rw [← hEq5]; ext w; simp only [mem_insert, mem_union, mem_singleton]; constructor
    · rintro (rfl | (rfl | rfl) | (rfl | rfl)) <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
  have hcross_out : ∀ (p q : P) (Mp : Line), p ∈ Y → o F L p = 5 → Mp ∈ thru (Anc F L) a1 → p ∈ Mp \ L →
      q ∈ Y → q ∉ Mp \ L → ({p, q} : Line) ∈ OutY := fun p q Mp hpY ho5p hMpa hpMp hqY hqnot => by
    obtain ⟨_, _, Mp', hMp'a, hpMp', _, hout⟩ := type2a_o5_props g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 hpY ho5p
    have hEqM : Mp' = Mp := by
      by_contra hne
      exact disjoint_left.1 (show Disjoint (Mp' \ L) (Mp \ L) from hpda1 hMp'a hMpa hne)
        (mem_sdiff.2 ⟨hpMp', (mem_sdiff.1 hpMp).2⟩) hpMp
    exact hout q hqY fun hqM => hqnot (hEqM ▸ mem_sdiff.2 ⟨hqM, (mem_sdiff.1 (mem_of_mem_erase hqY)).2⟩)
  have h5_perm : ∀ (a b c d e : P), ({a, b, c, d, e} : Finset P) = ({z0, p1, q1, p2, q2} : Finset P) → ({a, b, c, d, e} : Finset P) = Y.erase y0 :=
    fun _ _ _ _ _ h => h.trans hY5_eq.symm
  -- Kies 2 verschillende punten w1, w2 met o = 5 in Y.erase y0 = {z0, p1, q1, p2, q2}:
  obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.1 (by omega : 1 < (Y.filter (fun p => o F L p = 5)).card)
  have hw1Y := (mem_filter.1 hw1).1; have hw1o := (mem_filter.1 hw1).2
  have hw2Y := (mem_filter.1 hw2).1; have hw2o := (mem_filter.1 hw2).2
  have hw1_in : w1 ∈ ({z0, p1, q1, p2, q2} : Finset P) := hY5_eq ▸ mem_erase.2
    ⟨(type2a_o5_props g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 hw1Y hw1o).1, hw1Y⟩
  have hw2_in : w2 ∈ ({z0, p1, q1, p2, q2} : Finset P) := hY5_eq ▸ mem_erase.2
    ⟨(type2a_o5_props g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 hw2Y hw2o).1, hw2Y⟩
  have hp1_in : p1 ∈ M1 \ L := hM1eq.symm ▸ mem_insert_self _ _
  have hq1_in : q1 ∈ M1 \ L := hM1eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hp2_in : p2 ∈ M2 \ L := hM2eq.symm ▸ mem_insert_self _ _
  have hq2_in : q2 ∈ M2 \ L := hM2eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hnot_M0_p1 : p1 ∉ M0 \ L := fun h => disjoint_left.1 hd01 h hp1_in
  have hnot_M0_q1 : q1 ∉ M0 \ L := fun h => disjoint_left.1 hd01 h hq1_in
  have hnot_M0_p2 : p2 ∉ M0 \ L := fun h => disjoint_left.1 hd02 h hp2_in
  have hnot_M0_q2 : q2 ∉ M0 \ L := fun h => disjoint_left.1 hd02 h hq2_in
  have hnot_M1_p2 : p2 ∉ M1 \ L := fun h => disjoint_left.1 hd12 h hp2_in
  have hnot_M1_q2 : q2 ∉ M1 \ L := fun h => disjoint_left.1 hd12 h hq2_in
  have hnot_M2_p1 : p1 ∉ M2 \ L := fun h => disjoint_left.1 hd12 hp1_in h
  have hnot_M2_q1 : q1 ∉ M2 \ L := fun h => disjoint_left.1 hd12 hq1_in h
  -- Alle 10 ongesorteerde paren van {z0, p1, q1, p2, q2} sluiten direct via h5_all!
  have h5_fast : ∀ (a b c d e : P),
      (∀ x, x ∈ ({a, b, c, d, e} : Finset P) ↔ x ∈ ({z0, p1, q1, p2, q2} : Finset P)) → ({a, b, c, d, e} : Finset P) = Y.erase y0 :=
    fun _ _ _ _ _ h => h5_perm _ _ _ _ _ (Finset.ext h)
  have hpair_z0_p1 : o F L z0 = 5 → o F L p1 = 5 → _ := fun hz hp =>
    h5_all q1 z0 p2 p1 q2 (h5_fast _ _ _ _ _ fun x => by simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp))
      (hcross_out z0 p2 M0 hz0Y hz hM0a hz0ML hp2Y hnot_M0_p2) (hcross_out p1 q2 M1 hp1Y hp hM1a hp1_in hq2Y hnot_M1_q2)
  have hpair_z0_q1 : o F L z0 = 5 → o F L q1 = 5 → _ := fun hz hq =>
    h5_all p1 z0 p2 q1 q2 (h5_fast _ _ _ _ _ fun x => by simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp))
      (hcross_out z0 p2 M0 hz0Y hz hM0a hz0ML hp2Y hnot_M0_p2) (hcross_out q1 q2 M1 hq1Y hq hM1a hq1_in hq2Y hnot_M1_q2)
  have hpair_z0_p2 : o F L z0 = 5 → o F L p2 = 5 → _ := fun hz hp =>
    h5_all q2 z0 p1 p2 q1 (h5_fast _ _ _ _ _ fun x => by simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp))
      (hcross_out z0 p1 M0 hz0Y hz hM0a hz0ML hp1Y hnot_M0_p1) (hcross_out p2 q1 M2 hp2Y hp hM2a hp2_in hq1Y hnot_M2_q1)
  have hpair_z0_q2 : o F L z0 = 5 → o F L q2 = 5 → _ := fun hz hq =>
    h5_all p2 z0 p1 q2 q1 (h5_fast _ _ _ _ _ fun x => by simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp))
      (hcross_out z0 p1 M0 hz0Y hz hM0a hz0ML hp1Y hnot_M0_p1) (hcross_out q2 q1 M2 hq2Y hq hM2a hq2_in hq1Y hnot_M2_q1)
  have hpair_p1_q1 : o F L p1 = 5 → o F L q1 = 5 → _ := fun hp hq =>
    h5_all z0 p1 p2 q1 q2 (h5_fast _ _ _ _ _ fun x => by simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp))
      (hcross_out p1 p2 M1 hp1Y hp hM1a hp1_in hp2Y hnot_M1_p2) (hcross_out q1 q2 M1 hq1Y hq hM1a hq1_in hq2Y hnot_M1_q2)
  have hpair_p2_q2 : o F L p2 = 5 → o F L q2 = 5 → _ := fun hp hq =>
    h5_all z0 p2 p1 q2 q1 (h5_fast _ _ _ _ _ fun x => by simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp))
      (hcross_out p2 p1 M2 hp2Y hp hM2a hp2_in hp1Y hnot_M2_p1) (hcross_out q2 q1 M2 hq2Y hq hM2a hq2_in hq1Y hnot_M2_q1)
  have hpair_p1_p2 : o F L p1 = 5 → o F L p2 = 5 → _ := fun h1 h2 =>
    h5_all z0 p1 q2 p2 q1 (h5_fast _ _ _ _ _ fun x => by simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp))
      (hcross_out p1 q2 M1 hp1Y h1 hM1a hp1_in hq2Y hnot_M1_q2) (hcross_out p2 q1 M2 hp2Y h2 hM2a hp2_in hq1Y hnot_M2_q1)
  have hpair_p1_q2 : o F L p1 = 5 → o F L q2 = 5 → _ := fun h1 h2 =>
    h5_all z0 p1 p2 q2 q1 (h5_fast _ _ _ _ _ fun x => by simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp))
      (hcross_out p1 p2 M1 hp1Y h1 hM1a hp1_in hp2Y hnot_M1_p2) (hcross_out q2 q1 M2 hq2Y h2 hM2a hq2_in hq1Y hnot_M2_q1)
  have hpair_q1_p2 : o F L q1 = 5 → o F L p2 = 5 → _ := fun h1 h2 =>
    h5_all z0 q1 q2 p2 p1 (h5_fast _ _ _ _ _ fun x => by simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp))
      (hcross_out q1 q2 M1 hq1Y h1 hM1a hq1_in hq2Y hnot_M1_q2) (hcross_out p2 p1 M2 hp2Y h2 hM2a hp2_in hp1Y hnot_M2_p1)
  have hpair_q1_q2 : o F L q1 = 5 → o F L q2 = 5 → _ := fun h1 h2 =>
    h5_all z0 q1 p2 q2 p1 (h5_fast _ _ _ _ _ fun x => by simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp))
      (hcross_out q1 p2 M1 hq1Y h1 hM1a hq1_in hp2Y hnot_M1_p2) (hcross_out q2 p1 M2 hq2Y h2 hM2a hq2_in hp1Y hnot_M2_p1)
  simp only [mem_insert, mem_singleton] at hw1_in hw2_in
  rcases hw1_in with h1 | h1 | h1 | h1 | h1 <;> rcases hw2_in with h2 | h2 | h2 | h2 | h2
  · exact absurd (h1.trans h2.symm) hw12
  · exact hpair_z0_p1 (h1 ▸ hw1o) (h2 ▸ hw2o)
  · exact hpair_z0_q1 (h1 ▸ hw1o) (h2 ▸ hw2o)
  · exact hpair_z0_p2 (h1 ▸ hw1o) (h2 ▸ hw2o)
  · exact hpair_z0_q2 (h1 ▸ hw1o) (h2 ▸ hw2o)
  · exact hpair_z0_p1 (h2 ▸ hw2o) (h1 ▸ hw1o)
  · exact absurd (h1.trans h2.symm) hw12
  · exact hpair_p1_q1 (h1 ▸ hw1o) (h2 ▸ hw2o)
  · exact hpair_p1_p2 (h1 ▸ hw1o) (h2 ▸ hw2o)
  · exact hpair_p1_q2 (h1 ▸ hw1o) (h2 ▸ hw2o)
  · exact hpair_z0_q1 (h2 ▸ hw2o) (h1 ▸ hw1o)
  · exact hpair_p1_q1 (h2 ▸ hw2o) (h1 ▸ hw1o)
  · exact absurd (h1.trans h2.symm) hw12
  · exact hpair_q1_p2 (h1 ▸ hw1o) (h2 ▸ hw2o)
  · exact hpair_q1_q2 (h1 ▸ hw1o) (h2 ▸ hw2o)
  · exact hpair_z0_p2 (h2 ▸ hw2o) (h1 ▸ hw1o)
  · exact hpair_p1_p2 (h2 ▸ hw2o) (h1 ▸ hw1o)
  · exact hpair_q1_p2 (h2 ▸ hw2o) (h1 ▸ hw1o)
  · exact absurd (h1.trans h2.symm) hw12
  · exact hpair_p2_q2 (h1 ▸ hw1o) (h2 ▸ hw2o)
  · exact hpair_z0_q2 (h2 ▸ hw2o) (h1 ▸ hw1o)
  · exact hpair_p1_q2 (h2 ▸ hw2o) (h1 ▸ hw1o)
  · exact hpair_q1_q2 (h2 ▸ hw2o) (h1 ▸ hw1o)
  · exact hpair_p2_q2 (h2 ▸ hw2o) (h1 ▸ hw1o)
  · exact absurd (h1.trans h2.symm) hw12

private theorem type2a_finish_le1 {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6) (hS6 : (S6 F L).card = 0)
    {xStar y0 a0 : P} (hxStarL : xStar ∉ L) (hy0L : y0 ∉ L) (hxy0 : xStar ≠ y0) (ha0L : a0 ∈ L)
    (hMstar : ({a0, xStar, y0} : Line) ∈ Anc F L) (ho5 : o F L xStar = 5)
    {a1 : P} (ha1 : a1 ∈ (L.erase a0).filter (fun a => r F L a = 3))
    (hR3y_le4 : ((L.erase a0).filter (fun a => r F L a = 3)).card ≤ 4)
    (y1 : P) (hy1 : y1 ∈ ((univ \ L).erase xStar).erase y0)
    (M0 : Finset Line)
    (hM0_sub : M0 ⊆ (Out F L).filter (fun M => M \ L ⊆ (univ \ L).erase xStar))
    (hM0_noty1 : ∀ M ∈ M0, y1 ∉ M)
    (hM0_pd : ∀ A ∈ M0, ∀ B ∈ M0, A ≠ B → Disjoint A B)
    (hM0_pi : ∀ a ∈ L, 1 ≤ r F L a → ∀ x ∈ (univ \ L).erase xStar, ({a, x} : Line) ∈ F →
      6 < r F L a + o F L x → x = y1 ∨ ∃ M ∈ M0, x ∈ M)
    (hx1_not_y1 : ∀ x ∈ (univ \ L).erase xStar, r F L a0 = 3 → o F L x = 5 → ({a0, x} : Line) ∈ F → x ≠ y1)
    (hrem_le1 : u F L > 0 → (((D6 F L).erase xStar).filter (fun z => z ≠ y1 ∧ ∀ M ∈ M0, z ∉ M)).card ≤ 1) :
    EFL13Completion.Colorable F := by
  classical
  let Y := (univ \ L).erase xStar
  let Mstar : Line := {a0, xStar, y0}
  let HY := (Hp F L).filter (fun M => M ≠ L ∧ M \ L ⊆ Y)
  obtain ⟨hthruX, _, _, _⟩ := type2a_xstar_struct g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5
  have ha1L := mem_of_mem_erase (mem_filter.1 ha1).1
  have ha1ne := ne_of_mem_erase (mem_filter.1 ha1).1
  obtain ⟨hEqY, h2a1, _⟩ := type2a_r3_partition g hL h6 hxStarL ha0L hMstar hthruX ha1L ha1ne (mem_filter.1 ha1).2
  have hu_le4 : u F L ≤ 4 := by
    have h2u : 2 ≤ (L.filter (fun a => 0 < r F L a)).card := by
      rw [← card_pair ha1ne]; apply card_le_card; intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact mem_filter.2 ⟨ha1L, by have := (mem_filter.1 ha1).2; omega⟩
      · rw [mem_singleton.1 ha]; exact mem_filter.2 ⟨ha0L, card_pos.2 ⟨Mstar, mem_thru.2 ⟨hMstar, mem_insert_self _ _⟩⟩⟩
    unfold u; omega
  let remD6 := ((D6 F L).erase xStar).filter (fun z => z ≠ y1 ∧ ∀ M ∈ M0, z ∉ M)
  by_cases hu0 : u F L = 0
  · obtain ⟨Ccp, cpCol, h1, h2, h3, h4, h5, h6'⟩ :=
      type2a_copies_avoid_cg g hL h6 hxStarL hy0L hxy0 ha0L hMstar hthruX y1 hy1 hR3y_le4 hx1_not_y1 ∅ (fun _ h => absurd h (notMem_empty _))
    exact build_2a g hL h6 hS6 hxStarL hy0L hxy0 ha0L hMstar ho5 y1 hy1 M0 hM0_sub hM0_noty1 hM0_pd hM0_pi
      ∅ (empty_subset _) (fun _ h => absurd h (notMem_empty _)) Ccp cpCol h1 h2 h3 h4 h5 h6' (fun h => by omega) (fun h => by omega)
  · have hrem1 : remD6.card ≤ 1 := hrem_le1 (by omega)
    by_cases hr0 : remD6.card = 0
    · have hE : remD6 = ∅ := card_eq_zero.1 hr0
      obtain ⟨Ccp, cpCol, h1, h2, h3, h4, h5, h6'⟩ :=
        type2a_copies_avoid_cg g hL h6 hxStarL hy0L hxy0 ha0L hMstar hthruX y1 hy1 hR3y_le4 hx1_not_y1 ∅ (fun _ h => absurd h (notMem_empty _))
      refine build_2a g hL h6 hS6 hxStarL hy0L hxy0 ha0L hMstar ho5 y1 hy1 M0 hM0_sub hM0_noty1 hM0_pd hM0_pi
        ∅ (empty_subset _) (fun _ h => absurd h (notMem_empty _)) Ccp cpCol h1 h2 h3 h4 h5 h6' ?_ ?_
      · intro _ x hxD
        by_cases hxS : x = xStar; · exact Or.inl hxS
        by_cases hxy : x = y1; · exact Or.inr (Or.inl hxy)
        by_contra hno; push Not at hno
        exact notMem_empty x (hE ▸ mem_filter.2 ⟨mem_erase.2 ⟨hxS, hxD⟩, hxy, hno.2.2.1⟩)
      · intro _
        have hEq7 : (univ \ L).filter (fun x => (∀ N ∈ (∅ : Finset Line), x ∉ N) ∧
            (x ∈ D6 F L → x = xStar ∨ x = y1 ∨ ∃ M ∈ M0, x ∈ M)) = univ \ L := eq_of_subset_of_card_le (filter_subset _ _) (by
          apply card_le_card; intro x hxX
          refine mem_filter.2 ⟨hxX, fun _ h => absurd h (notMem_empty _), fun hxD => ?_⟩
          by_cases hxS : x = xStar; · exact Or.inl hxS
          by_cases hxy : x = y1; · exact Or.inr (Or.inl hxy)
          by_contra hno; push Not at hno
          exact notMem_empty x (hE ▸ mem_filter.2 ⟨mem_erase.2 ⟨hxS, hxD⟩, hxy, hno.2.2⟩))
        rw [hEq7, card_outside_seven h6]; omega
    · have hr1 : remD6.card = 1 := by omega
      obtain ⟨z, hzEq⟩ := card_eq_one.1 hr1
      have hzm : z ∈ remD6 := hzEq ▸ mem_singleton_self z
      have hzY : z ∈ Y := erase_subset_erase xStar (filter_subset _ _) (mem_filter.1 hzm).1
      change _ = Y at hEqY
      obtain ⟨Nz, hNza, hzNz⟩ := mem_biUnion.1 (hEqY.symm ▸ hzY)
      have hNzA := (mem_thru.1 hNza).1
      have hNzHY : Nz ∈ HY := mem_filter.2 ⟨mem_filter.2 ⟨(mem_filter.1 hNzA).1, Or.inr (two_sdiff g (mem_union_left _ hNzA))⟩,
        (mem_filter.1 hNzA).2.1, fun w hw => hEqY ▸ mem_biUnion.2 ⟨Nz, hNza, hw⟩⟩
      have hNznotM0 : Nz ∉ M0 := fun h => disjoint_left.1 anc_disjoint_out hNzA (mem_filter.1 (hM0_sub h)).1
      obtain ⟨Ccp, cpCol, h1, h2, h3, h4, h5, h6'⟩ :=
        type2a_copies_avoid_cg g hL h6 hxStarL hy0L hxy0 ha0L hMstar hthruX y1 hy1 hR3y_le4 hx1_not_y1 {Nz}
          (fun A hA B hB hne => absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne)
      refine build_2a g hL h6 hS6 hxStarL hy0L hxy0 ha0L hMstar ho5 y1 hy1 M0 hM0_sub hM0_noty1 hM0_pd hM0_pi
        {Nz} (singleton_subset_iff.2 (mem_sdiff.2 ⟨hNzHY, hNznotM0⟩))
        (fun A hA B hB hne => absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne)
        Ccp cpCol h1 h2 h3 h4 h5 h6' ?_ ?_
      · intro _ x hxD
        by_cases hxS : x = xStar; · exact Or.inl hxS
        by_cases hxy : x = y1; · exact Or.inr (Or.inl hxy)
        by_cases hM : ∃ M ∈ M0, x ∈ M; · exact Or.inr (Or.inr (Or.inl hM))
        push Not at hM
        have hxz : x = z := mem_singleton.1 (hzEq ▸ mem_filter.2 ⟨mem_erase.2 ⟨hxS, hxD⟩, hxy, hM⟩)
        exact Or.inr (Or.inr (Or.inr ⟨Nz, mem_singleton_self _, hxz ▸ (mem_sdiff.1 hzNz).1⟩))
      · intro _
        have hsub : (univ \ L) \ (Nz \ L) ⊆ (univ \ L).filter (fun x => (∀ N ∈ ({Nz} : Finset Line), x ∉ N) ∧
            (x ∈ D6 F L → x = xStar ∨ x = y1 ∨ ∃ M ∈ M0, x ∈ M)) := fun x hx => by
          obtain ⟨hxX, hxnotN⟩ := mem_sdiff.1 hx
          refine mem_filter.2 ⟨hxX, fun N hN hxN => hxnotN (mem_sdiff.2 ⟨(mem_singleton.1 hN) ▸ hxN, (mem_sdiff.1 hxX).2⟩), fun hxD => ?_⟩
          by_cases hxS : x = xStar; · exact Or.inl hxS
          by_cases hxy : x = y1; · exact Or.inr (Or.inl hxy)
          by_contra hno; push Not at hno
          have hxz : x = z := mem_singleton.1 (hzEq ▸ mem_filter.2 ⟨mem_erase.2 ⟨hxS, hxD⟩, hxy, hno.2.2⟩)
          exact hxnotN (hxz ▸ hzNz)
        have h5 : 5 ≤ ((univ \ L) \ (Nz \ L)).card := by
          rw [card_sdiff_of_subset (fun w hw => mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hw).2⟩), card_outside_seven h6, h2a1 Nz hNza]
        exact (le_trans (by omega : u F L ≤ 5) (h5.trans (card_le_card hsub)))

private theorem type2a_finish_u1 {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6) (hS6 : (S6 F L).card = 0)
    {xStar y0 a0 : P} (hxStarL : xStar ∉ L) (hy0L : y0 ∉ L) (hxy0 : xStar ≠ y0) (ha0L : a0 ∈ L)
    (hMstar : ({a0, xStar, y0} : Line) ∈ Anc F L) (ho5 : o F L xStar = 5)
    {a1 : P} (ha1 : a1 ∈ (L.erase a0).filter (fun a => r F L a = 3))
    (hR3y_le4 : ((L.erase a0).filter (fun a => r F L a = 3)).card ≤ 4)
    (hu1 : u F L = 1)
    (y1 : P) (hy1 : y1 ∈ ((univ \ L).erase xStar).erase y0)
    (M0 : Finset Line)
    (hM0_sub : M0 ⊆ (Out F L).filter (fun M => M \ L ⊆ (univ \ L).erase xStar))
    (hM0_noty1 : ∀ M ∈ M0, y1 ∉ M)
    (hM0_pd : ∀ A ∈ M0, ∀ B ∈ M0, A ≠ B → Disjoint A B)
    (hM0_pi : ∀ a ∈ L, 1 ≤ r F L a → ∀ x ∈ (univ \ L).erase xStar, ({a, x} : Line) ∈ F →
      6 < r F L a + o F L x → x = y1 ∨ ∃ M ∈ M0, x ∈ M)
    (hx1_not_y1 : ∀ x ∈ (univ \ L).erase xStar, r F L a0 = 3 → o F L x = 5 → ({a0, x} : Line) ∈ F → x ≠ y1)
    (hrem_le3 : (((D6 F L).erase xStar).filter (fun z => z ≠ y1 ∧ ∀ M ∈ M0, z ∉ M)).card ≤ 3) :
    EFL13Completion.Colorable F := by
  classical
  let Y := (univ \ L).erase xStar
  let Mstar : Line := {a0, xStar, y0}
  let HY := (Hp F L).filter (fun M => M ≠ L ∧ M \ L ⊆ Y)
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hxStarL⟩), card_outside_seven h6]
  obtain ⟨hthruX, _, _, _⟩ := type2a_xstar_struct g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5
  let remD6 := ((D6 F L).erase xStar).filter (fun z => z ≠ y1 ∧ ∀ M ∈ M0, z ∉ M)
  change remD6.card ≤ 3 at hrem_le3
  by_cases hle1 : remD6.card ≤ 1
  · exact type2a_finish_le1 g hL h6 hS6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 hR3y_le4 y1 hy1 M0 hM0_sub hM0_noty1 hM0_pd hM0_pi hx1_not_y1 (fun _ => hle1)
  · -- remD6.card ∈ {2, 3}: kies paarsgewijs disjuncte Cg ⊆ HY \ M0 die remD6 dekt!
    have hpair_HY : ∀ d ∈ remD6, ∀ w ∈ Y, d ≠ w → ∃ N ∈ HY \ M0, N \ L = {d, w} := fun d hd w hw hdw => by
      obtain ⟨N, hNH, hNL, hNeq⟩ := d6_pair_line g h6 (mem_of_mem_erase (mem_filter.1 hd).1) (mem_sdiff.1 (mem_of_mem_erase hw)).2 hdw
      have hsubY : N \ L ⊆ Y := by
        rw [hNeq]; intro u hu; rcases mem_insert.1 hu with rfl | hu
        exact erase_subset_erase xStar (filter_subset _ _) (mem_filter.1 hd).1; rw [mem_singleton.1 hu]; exact hw
      have hnotM0 : N ∉ M0 := fun hM => (mem_filter.1 hd).2.2 N hM (mem_sdiff.1 (hNeq.symm ▸ mem_insert_self _ _)).1
      exact ⟨N, mem_sdiff.2 ⟨mem_filter.2 ⟨hNH, hNL, hsubY⟩, hnotM0⟩, hNeq⟩
    have hex_Cg : ∃ Cg ⊆ HY \ M0, (∀ A ∈ Cg, ∀ B ∈ Cg, A ≠ B → Disjoint A B) ∧ (∀ z ∈ remD6, ∃ N ∈ Cg, z ∈ N) := by
      by_cases h2 : remD6.card = 2
      · obtain ⟨z1, z2, hz12, hzEq⟩ := card_eq_two.1 h2
        have hz1 := hzEq ▸ mem_insert_self _ _; have hz2 := hzEq ▸ mem_insert_of_mem (mem_singleton_self _)
        obtain ⟨N1, hN1, hN1eq⟩ := hpair_HY z1 hz1 z2 (erase_subset_erase xStar (filter_subset _ _) (mem_filter.1 hz2).1) hz12
        refine ⟨{N1}, singleton_subset_iff.2 hN1, fun A hA B hB hne => absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne, fun z hz => ?_⟩
        rcases mem_insert.1 (hzEq ▸ hz) with rfl | h
        · exact ⟨N1, mem_singleton_self _, (mem_sdiff.1 (hN1eq.symm ▸ mem_insert_self _ _)).1⟩
        · exact ⟨N1, mem_singleton_self _, (mem_singleton.1 h) ▸ (mem_sdiff.1 (hN1eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
      · have h3 : remD6.card = 3 := by omega
        obtain ⟨z1, hz1, z2, hz2, hz12⟩ := one_lt_card.1 (by omega : 1 < remD6.card)
        have hz3c : ((remD6.erase z1).erase z2).card = 1 := by rw [card_erase_of_mem (mem_erase.2 ⟨hz12.symm, hz2⟩), card_erase_of_mem hz1, h3]
        obtain ⟨z3, hz3Eq⟩ := card_eq_one.1 hz3c
        have hz3 : z3 ∈ remD6 := mem_of_mem_erase (mem_of_mem_erase (hz3Eq ▸ mem_singleton_self z3))
        have hz13 : z1 ≠ z3 := (ne_of_mem_erase (mem_of_mem_erase (hz3Eq ▸ mem_singleton_self z3))).symm
        have hz23 : z2 ≠ z3 := (ne_of_mem_erase (hz3Eq ▸ mem_singleton_self z3)).symm
        have hz1Y := erase_subset_erase xStar (filter_subset _ _) (mem_filter.1 hz1).1
        have hz2Y := erase_subset_erase xStar (filter_subset _ _) (mem_filter.1 hz2).1
        have hz3Y := erase_subset_erase xStar (filter_subset _ _) (mem_filter.1 hz3).1
        obtain ⟨N1, hN1, hN1eq⟩ := hpair_HY z1 hz1 z2 hz2Y hz12
        have hW3 : (Y \ {z1, z2, z3}).card = 3 := by
          rw [card_sdiff_of_subset (fun u hu => by
            rcases mem_insert.1 hu with rfl | hu; exact hz1Y
            rcases mem_insert.1 hu with rfl | hu; exact hz2Y; rw [mem_singleton.1 hu]; exact hz3Y),
            hY6, card_insert_of_notMem (by simp [hz12, hz13]), card_pair hz23]
        obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.1 (by omega : 1 < (Y \ {z1, z2, z3}).card)
        have hw1ne3 : z3 ≠ w1 := fun h => (mem_sdiff.1 hw1).2 (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        have hw2ne3 : z3 ≠ w2 := fun h => (mem_sdiff.1 hw2).2 (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        obtain ⟨Mw1, hMw1, hMw1eq⟩ := hpair_HY z3 hz3 w1 (mem_sdiff.1 hw1).1 hw1ne3
        obtain ⟨Mw2, hMw2, hMw2eq⟩ := hpair_HY z3 hz3 w2 (mem_sdiff.1 hw2).1 hw2ne3
        have hdisj_of : ∀ (w : P) (Mw : Line), w ∈ Y \ {z1, z2, z3} → Mw \ L = {z3, w} → (∀ b ∈ L, b ∈ N1 → b ∉ Mw) → Disjoint N1 Mw :=
          fun w Mw hw hMweq hLdisj => disjoint_left.2 fun u hu1 hu2 => by
            by_cases huL : u ∈ L
            · exact hLdisj u huL hu1 hu2
            · have h1 : u ∈ ({z1, z2} : Finset P) := hN1eq ▸ mem_sdiff.2 ⟨hu1, huL⟩
              have h2 : u ∈ ({z3, w} : Finset P) := hMweq ▸ mem_sdiff.2 ⟨hu2, huL⟩
              rcases mem_insert.1 h1 with h1 | h1 <;> rcases mem_insert.1 h2 with h2 | h2
              · exact hz13 (h1.symm.trans h2)
              · exact (mem_sdiff.1 hw).2 ((mem_singleton.1 h2).symm ▸ h1.symm ▸ mem_insert_self _ _)
              · exact hz23 ((mem_singleton.1 h1).symm.trans h2)
              · exact (mem_sdiff.1 hw).2 ((mem_singleton.1 h2).symm ▸ (mem_singleton.1 h1).symm ▸ mem_insert_of_mem (mem_insert_self _ _))
        have hex_N2 : ∃ N2 ∈ HY \ M0, z3 ∈ N2 ∧ Disjoint N1 N2 := by
          by_cases hhit : ∃ b ∈ L, b ∈ N1 ∧ b ∈ Mw1
          · obtain ⟨b, hbL, hbN1, hbMw1⟩ := hhit
            refine ⟨Mw2, hMw2, (mem_sdiff.1 (hMw2eq.symm ▸ mem_insert_self _ _)).1, hdisj_of w2 Mw2 hw2 hMw2eq fun b' hb'L hb'N1 hb'Mw2 => ?_⟩
            have hbb' : b' = b := by
              by_contra hne
              exact (mem_filter.1 (mem_sdiff.1 hN1).1).2.1 (g.eq (mem_filter.1 (mem_filter.1 (mem_sdiff.1 hN1).1).1).1 hL hne hb'N1 hbN1 hb'L hbL)
            have hEqM := g.eq (mem_filter.1 (mem_filter.1 (mem_sdiff.1 hMw1).1).1).1 (mem_filter.1 (mem_filter.1 (mem_sdiff.1 hMw2).1).1).1
              (fun (h : z3 = b) => (mem_sdiff.1 (mem_of_mem_erase hz3Y)).2 (by rw [h]; exact hbL))
              (mem_sdiff.1 (hMw1eq.symm ▸ mem_insert_self _ _)).1 hbMw1
              (mem_sdiff.1 (hMw2eq.symm ▸ mem_insert_self _ _)).1 (hbb' ▸ hb'Mw2)
            have hw1in : w1 ∈ ({z3, w2} : Finset P) := hMw2eq ▸ hEqM ▸ hMw1eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.1 hw1in with h | h; exact hw1ne3 h.symm; exact hw12 (mem_singleton.1 h)
          · push Not at hhit
            exact ⟨Mw1, hMw1, (mem_sdiff.1 (hMw1eq.symm ▸ mem_insert_self _ _)).1, hdisj_of w1 Mw1 hw1 hMw1eq hhit⟩
        obtain ⟨N2, hN2, hz3N2, hdisj12⟩ := hex_N2
        refine ⟨{N1, N2}, fun M hM => by rcases mem_insert.1 hM with rfl | hM; exact hN1; rw [mem_singleton.1 hM]; exact hN2,
          fun A hA B hB hne => by
            rcases mem_insert.1 hA with h1 | h1 <;> rcases mem_insert.1 hB with h2 | h2
            · exact absurd (h1.trans h2.symm) hne
            · rw [h1, mem_singleton.1 h2]; exact hdisj12
            · rw [mem_singleton.1 h1, h2]; exact hdisj12.symm
            · exact absurd ((mem_singleton.1 h1).trans (mem_singleton.1 h2).symm) hne,
          fun z hz => by
            by_cases h1 : z = z1; · exact ⟨N1, mem_insert_self _ _, h1 ▸ (mem_sdiff.1 (hN1eq.symm ▸ mem_insert_self _ _)).1⟩
            by_cases h2 : z = z2; · exact ⟨N1, mem_insert_self _ _, h2 ▸ (mem_sdiff.1 (hN1eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
            · have h3' : z = z3 := mem_singleton.1 (hz3Eq ▸ mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hz⟩⟩)
              exact ⟨N2, mem_insert_of_mem (mem_singleton_self _), h3' ▸ hz3N2⟩⟩
    obtain ⟨Cg, hCg_sub, hCg_pd, hCg_cov⟩ := hex_Cg
    obtain ⟨Ccp, cpCol, h1, h2, h3, h4, h5, h6'⟩ :=
      type2a_copies_avoid_cg g hL h6 hxStarL hy0L hxy0 ha0L hMstar hthruX y1 hy1 hR3y_le4 hx1_not_y1 Cg hCg_pd
    refine build_2a g hL h6 hS6 hxStarL hy0L hxy0 ha0L hMstar ho5 y1 hy1 M0 hM0_sub hM0_noty1 hM0_pd hM0_pi
      Cg hCg_sub hCg_pd Ccp cpCol h1 h2 h3 h4 h5 h6' ?_ ?_
    · intro _ x hxD
      by_cases hxS : x = xStar; · exact Or.inl hxS
      by_cases hxy : x = y1; · exact Or.inr (Or.inl hxy)
      by_cases hM : ∃ M ∈ M0, x ∈ M; · exact Or.inr (Or.inr (Or.inl hM))
      push Not at hM
      exact Or.inr (Or.inr (Or.inr (hCg_cov x (mem_filter.2 ⟨mem_erase.2 ⟨hxS, hxD⟩, hxy, hM⟩))))
    · intro _
      have hxS_in : xStar ∈ (univ \ L).filter (fun x => (∀ N ∈ Cg, x ∉ N) ∧
          (x ∈ D6 F L → x = xStar ∨ x = y1 ∨ ∃ M ∈ M0, x ∈ M)) :=
        mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hxStarL⟩,
          fun N hN hxN => ne_of_mem_erase ((mem_filter.1 (mem_sdiff.1 (hCg_sub hN)).1).2.2 (mem_sdiff.2 ⟨hxN, hxStarL⟩)) rfl,
          fun _ => Or.inl rfl⟩
      have hpos : 1 ≤ ((univ \ L).filter (fun x => (∀ N ∈ Cg, x ∉ N) ∧
          (x ∈ D6 F L → x = xStar ∨ x = y1 ∨ ∃ M ∈ M0, x ∈ M))).card := card_pos.2 ⟨xStar, hxS_in⟩
      omega

private theorem type2a_pi_at_most_one {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6) (hS6 : (S6 F L).card = 0)
    {xStar y0 a0 : P} (hxStarL : xStar ∉ L) (hy0L : y0 ∉ L) (hxy0 : xStar ≠ y0) (ha0L : a0 ∈ L)
    (hMstar : ({a0, xStar, y0} : Line) ∈ Anc F L) (ho5 : o F L xStar = 5)
    {a1 : P} (ha1 : a1 ∈ (L.erase a0).filter (fun a => r F L a = 3))
    (ho5_le1 : (((univ \ L).erase xStar).filter (fun p => o F L p = 5)).card ≤ 1) :
    let Y := (univ \ L).erase xStar
    let PiY := Y.filter (fun x => ∃ a ∈ L, 1 ≤ r F L a ∧ ({a, x} : Line) ∈ F ∧ 6 < r F L a + o F L x)
    PiY.card ≤ 1 ∧ y0 ∉ PiY ∧
    (∀ x ∈ PiY, o F L x = 5 ∨ (r F L a0 = 3 ∧ o F L x = 4 ∧ ({a0, x} : Line) ∈ F)) := by
  classical
  let Y := (univ \ L).erase xStar
  let Mstar : Line := {a0, xStar, y0}
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hxStarL⟩), card_outside_seven h6]
  have hy0Y : y0 ∈ Y := mem_erase.2 ⟨hxy0.symm, mem_sdiff.2 ⟨mem_univ _, hy0L⟩⟩
  obtain ⟨hthruX, _, _, _⟩ := type2a_xstar_struct g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5
  obtain ⟨hr_le3, hgstar_sub⟩ := type2a_r_le3 g hL h6 hxStarL hy0L hxy0 ha0L hMstar hthruX
  have ha1L := mem_of_mem_erase (mem_filter.1 ha1).1
  have ha1ne := ne_of_mem_erase (mem_filter.1 ha1).1
  obtain ⟨hEqY1, _, _⟩ := type2a_r3_partition g hL h6 hxStarL ha0L hMstar hthruX ha1L ha1ne (mem_filter.1 ha1).2
  change _ = Y at hEqY1
  let PiY := Y.filter (fun x => ∃ a ∈ L, 1 ≤ r F L a ∧ ({a, x} : Line) ∈ F ∧ 6 < r F L a + o F L x)
  have hchar : ∀ x ∈ PiY, o F L x = 5 ∨ (r F L a0 = 3 ∧ o F L x = 4 ∧ ({a0, x} : Line) ∈ F) := fun x hx => by
    obtain ⟨hxY, a, haL, _, haxF, hgt⟩ := mem_filter.1 hx
    have hxL := (mem_sdiff.1 (mem_of_mem_erase hxY)).2
    have ho_le5 : o F L x ≤ 5 := by
      have hb := outside_budget g hxL; rw [card_outside_seven h6] at hb
      have hne6 : o F L x ≠ 6 := fun h => absurd (card_pos.2 ⟨x, mem_s6.2 ⟨hxL, h⟩⟩) (by omega)
      omega
    have hra3 := hr_le3 a haL
    by_cases ho5x : o F L x = 5
    · exact Or.inl ho5x
    · right
      have hr3 : r F L a = 3 := by omega
      have ho4 : o F L x = 4 := by omega
      have haa0 : a = a0 := by
        by_contra hne
        obtain ⟨hEqY, _, _⟩ := type2a_r3_partition g hL h6 hxStarL ha0L hMstar hthruX haL hne hr3
        change _ = Y at hEqY
        obtain ⟨M, hMa, hxM⟩ := mem_biUnion.1 (hEqY.symm ▸ hxY)
        exact not_pair g (mem_thru.1 hMa).1 haL hxL (mem_thru.1 hMa).2 (mem_sdiff.1 hxM).1 haxF
      exact ⟨haa0 ▸ hr3, ho4, haa0 ▸ haxF⟩
  have hy0_not : y0 ∉ PiY := fun hy => by
    rcases hchar y0 hy with ho5y | ⟨_, _, ha0y⟩
    · exact (type2a_o5_props g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 hy0Y ho5y).1 rfl
    · exact not_pair g hMstar ha0L hy0L (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) ha0y
  have hle1 : PiY.card ≤ 1 := by
    by_cases hra03 : r F L a0 = 3
    · let gs := (thru (Anc F L) a0).erase Mstar
      have hMin : Mstar ∈ thru (Anc F L) a0 := mem_thru.2 ⟨hMstar, mem_insert_self _ _⟩
      have hgs2 : gs.card = 2 := by rw [card_erase_of_mem hMin]; unfold r at hra03; omega
      have hpd : (gs : Set Line).PairwiseDisjoint (fun M => M \ L) := fun M hM N hN hne => by
        rw [Function.onFun, disjoint_left]; intro z hz1 hz2
        exact hne (g.eq (mem_filter.1 (mem_thru.1 (mem_of_mem_erase hM)).1).1 (mem_filter.1 (mem_thru.1 (mem_of_mem_erase hN)).1).1
          (fun (h : z = a0) => (mem_sdiff.1 hz1).2 (by rw [h]; exact ha0L))
          (mem_sdiff.1 hz1).1 (mem_thru.1 (mem_of_mem_erase hM)).2 (mem_sdiff.1 hz2).1 (mem_thru.1 (mem_of_mem_erase hN)).2)
      have hcov_ge4 : 4 ≤ (gs.biUnion (fun M => M \ L)).card := by
        rw [card_biUnion hpd]
        have hs := card_nsmul_le_sum gs (fun M => (M \ L).card) 2 fun M hM => two_sdiff g (mem_union_left _ (mem_thru.1 (mem_of_mem_erase hM)).1)
        change gs.card * 2 ≤ _ at hs; omega
      have hsub5 : gs.biUnion (fun M => M \ L) ⊆ Y.erase y0 := fun z hz => by obtain ⟨M, hM, hzM⟩ := mem_biUnion.1 hz; exact hgstar_sub M hM hzM
      have hPi_sub : PiY ⊆ (Y.erase y0) \ gs.biUnion (fun M => M \ L) := fun x hx => by
        have hxY := (mem_filter.1 hx).1
        refine mem_sdiff.2 ⟨mem_erase.2 ⟨fun h => hy0_not (h ▸ hx), hxY⟩, fun hcov => ?_⟩
        obtain ⟨Mg, hMg, hxMg⟩ := mem_biUnion.1 hcov
        rcases hchar x hx with ho5x | ⟨_, _, ha0x⟩
        · obtain ⟨Ma1, hMa1, hxMa1⟩ := mem_biUnion.1 (hEqY1.symm ▸ hxY)
          have hneM : Mg ≠ Ma1 := fun h => (mem_filter.1 (mem_thru.1 hMa1).1).2.1
            (g.eq (mem_filter.1 (mem_thru.1 hMa1).1).1 hL ha1ne (mem_thru.1 hMa1).2 (h ▸ (mem_thru.1 (mem_of_mem_erase hMg)).2) ha1L ha0L)
          have h2anc : 2 ≤ (thru (Anc F L) x).card := by
            rw [← card_pair hneM]; apply card_le_card; intro N hN
            rcases mem_insert.1 hN with rfl | hN
            · exact mem_thru.2 ⟨(mem_thru.1 (mem_of_mem_erase hMg)).1, (mem_sdiff.1 hxMg).1⟩
            · rw [mem_singleton.1 hN]; exact mem_thru.2 ⟨(mem_thru.1 hMa1).1, (mem_sdiff.1 hxMa1).1⟩
          have hb := outside_budget g (mem_sdiff.1 (mem_of_mem_erase hxY)).2; rw [card_outside_seven h6] at hb; omega
        · exact not_pair g (mem_thru.1 (mem_of_mem_erase hMg)).1 ha0L (mem_sdiff.1 (mem_of_mem_erase hxY)).2
            (mem_thru.1 (mem_of_mem_erase hMg)).2 (mem_sdiff.1 hxMg).1 ha0x
      have := (card_le_card hPi_sub).trans_eq (by rw [card_sdiff_of_subset hsub5, card_erase_of_mem hy0Y, hY6]); omega
    · have hsub : PiY ⊆ Y.filter (fun p => o F L p = 5) := fun x hx => by
        rcases hchar x hx with ho5x | ⟨h3, _, _⟩
        · exact mem_filter.2 ⟨(mem_filter.1 hx).1, ho5x⟩
        · exact absurd h3 hra03
      exact (card_le_card hsub).trans ho5_le1
  exact ⟨hle1, hy0_not, hchar⟩

private theorem type2a_u_ge2_d6y_eq6 {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6) (hS6 : (S6 F L).card = 0)
    {xStar y0 a0 : P} (hxStarL : xStar ∉ L) (hy0L : y0 ∉ L) (hxy0 : xStar ≠ y0) (ha0L : a0 ∈ L)
    (hMstar : ({a0, xStar, y0} : Line) ∈ Anc F L) (ho5 : o F L xStar = 5)
    {a1 : P} (ha1 : a1 ∈ (L.erase a0).filter (fun a => r F L a = 3))
    (hR3y_le4 : ((L.erase a0).filter (fun a => r F L a = 3)).card ≤ 4)
    (hu_ge2 : 2 ≤ u F L) (hD6all : (D6 F L).erase xStar = (univ \ L).erase xStar)
    (ho5_le1 : (((univ \ L).erase xStar).filter (fun p => o F L p = 5)).card ≤ 1) :
    EFL13Completion.Colorable F := by
  classical
  let Y := (univ \ L).erase xStar
  let OutY := (Out F L).filter (fun M => M \ L ⊆ Y)
  let Mstar : Line := {a0, xStar, y0}
  let AncY := (Anc F L).erase Mstar
  let Used := L.filter (fun a => 0 < r F L a)
  let PiY := Y.filter (fun x => ∃ a ∈ L, 1 ≤ r F L a ∧ ({a, x} : Line) ∈ F ∧ 6 < r F L a + o F L x)
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hxStarL⟩), card_outside_seven h6]
  have hy0Y : y0 ∈ Y := mem_erase.2 ⟨hxy0.symm, mem_sdiff.2 ⟨mem_univ _, hy0L⟩⟩
  obtain ⟨hthruX, _, _, _⟩ := type2a_xstar_struct g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5
  obtain ⟨hr_le3, _⟩ := type2a_r_le3 g hL h6 hxStarL hy0L hxy0 ha0L hMstar hthruX
  obtain ⟨hPi_le1, hy0notPi, _⟩ := type2a_pi_at_most_one g hL h6 hS6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 ho5_le1
  change PiY.card ≤ 1 at hPi_le1; change y0 ∉ PiY at hy0notPi
  change (D6 F L).erase xStar = Y at hD6all
  have hUsed_le4 : Used.card ≤ 4 := by
    have hU6 : Used.card ≤ 6 := (card_le_card (filter_subset _ _)).trans_eq h6
    unfold u at hu_ge2; change 2 ≤ 6 - Used.card at hu_ge2; omega
  have ha0U : a0 ∈ Used := mem_filter.2 ⟨ha0L, card_pos.2 ⟨Mstar, mem_thru.2 ⟨hMstar, mem_insert_self _ _⟩⟩⟩
  have hAnc_uniq : ∀ M ∈ Anc F L, ∀ a b : P, a ∈ L → b ∈ L → a ∈ M → b ∈ M → a = b := fun M hMA a b haL hbL haM hbM => by
    by_contra hne; exact (mem_filter.1 hMA).2.1 (g.eq (mem_filter.1 hMA).1 hL hne haM hbM haL hbL)
  have hAnc_get : ∀ M ∈ Anc F L, ∃ a ∈ Used, M ∈ thru (Anc F L) a := fun M hMA => by
    obtain ⟨a, haM, haL⟩ := not_disjoint_iff.1 (mem_filter.1 hMA).2.2.1
    exact ⟨a, mem_filter.2 ⟨haL, card_pos.2 ⟨M, mem_thru.2 ⟨hMA, haM⟩⟩⟩, mem_thru.2 ⟨hMA, haM⟩⟩
  have hAncY_le11 : AncY.card ≤ 11 := by
    have hsub : AncY ⊆ (thru (Anc F L) a0).erase Mstar ∪ (Used.erase a0).biUnion (fun a => thru (Anc F L) a) := fun M hM => by
      obtain ⟨a, haU, hMa⟩ := hAnc_get M (mem_of_mem_erase hM)
      by_cases haa0 : a = a0
      · exact mem_union_left _ (mem_erase.2 ⟨ne_of_mem_erase hM, haa0 ▸ hMa⟩)
      · exact mem_union_right _ (mem_biUnion.2 ⟨a, mem_erase.2 ⟨haa0, haU⟩, hMa⟩)
    have h1 : ((thru (Anc F L) a0).erase Mstar).card ≤ 2 := by
      rw [card_erase_of_mem (mem_thru.2 ⟨hMstar, mem_insert_self _ _⟩)]; have := hr_le3 a0 ha0L; unfold r at this; omega
    have h2 : ((Used.erase a0).biUnion (fun a => thru (Anc F L) a)).card ≤ 9 := by
      calc ((Used.erase a0).biUnion (fun a => thru (Anc F L) a)).card
          ≤ ∑ a ∈ Used.erase a0, (thru (Anc F L) a).card := card_biUnion_le
        _ ≤ ∑ _a ∈ Used.erase a0, 3 := sum_le_sum fun a ha => hr_le3 a (mem_filter.1 (mem_of_mem_erase ha)).1
        _ = (Used.erase a0).card * 3 := by rw [sum_const]; rfl
        _ ≤ 9 := by rw [card_erase_of_mem ha0U]; omega
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2))
  have hpair_HY : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ∃ M ∈ AncY ∪ OutY, M \ L = {u, v} := fun u hu v hv huv => by
    have huD : u ∈ D6 F L := mem_of_mem_erase (hD6all.symm ▸ hu)
    obtain ⟨N, hNH, hNL, hNeq⟩ := d6_pair_line g h6 huD (mem_sdiff.1 (mem_of_mem_erase hv)).2 huv
    have hsubY : N \ L ⊆ Y := by rw [hNeq]; intro z hz; rcases mem_insert.1 hz with rfl | hz; exact hu; rw [mem_singleton.1 hz]; exact hv
    rcases hp_cases hNH with rfl | hA | hO
    · exact absurd rfl hNL
    · refine ⟨N, mem_union_left _ (mem_erase.2 ⟨fun h => ?_, hA⟩), hNeq⟩
      exact ne_of_mem_erase (hsubY (mem_sdiff.2 ⟨h ▸ mem_insert_of_mem (mem_insert_self _ _), hxStarL⟩)) rfl
    · exact ⟨N, mem_union_right _ (mem_filter.2 ⟨hO, hsubY⟩), hNeq⟩
  have hOutY_ge4 : 4 ≤ OutY.card := by
    have h15 : (Y.powersetCard 2).card = 15 := by rw [card_powersetCard, hY6]; decide
    have hle : 15 ≤ (AncY ∪ OutY).card := by
      rw [← h15]; refine countVia (Y.powersetCard 2) (AncY ∪ OutY) (fun e M => M \ L = e) ?_ (fun _ _ _ _ _ _ h1 h2 => h1.symm.trans h2)
      intro e he; obtain ⟨hsub, hc2⟩ := mem_powersetCard.1 he; obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hc2
      exact hpair_HY u (hsub (mem_insert_self _ _)) v (hsub (mem_insert_of_mem (mem_singleton_self _))) huv
    have := hle.trans (card_union_le _ _); omega
  have hOutY_two : ∀ M ∈ OutY, (M \ L).card = 2 := fun M hM => by
    have hO := (mem_filter.1 hM).1; have h2 := two_sdiff g (mem_union_right _ hO)
    obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < (M \ L).card)
    exact d6_all_pairs g h6 (mem_of_mem_erase (hD6all.symm ▸ (mem_filter.1 hM).2 hu))
      (out_subset_hp g hO) (fun h => by rw [h, sdiff_self] at h2; simp at h2) (mem_sdiff.1 hu).1
  have hnot_star : ∀ v ∈ Y, ∃ E ∈ OutY, v ∉ E := fun v hv => by
    by_contra hall; push Not at hall
    let K5 := Y.erase v
    have hK5_5 : K5.card = 5 := by rw [card_erase_of_mem hv, hY6]
    let AncK5 (a : P) := ((thru (Anc F L) a).erase Mstar).filter (fun M => M \ L ⊆ K5)
    have hle2 : ∀ a ∈ Used, (AncK5 a).card ≤ 2 := fun a ha => by
      have hpd : (AncK5 a : Set Line).PairwiseDisjoint (fun M => M \ L) := fun M hM N hN hne => by
        rw [Function.onFun, disjoint_left]; intro z hz1 hz2
        exact hne (g.eq (mem_filter.1 (mem_thru.1 (mem_of_mem_erase (mem_filter.1 hM).1)).1).1
          (mem_filter.1 (mem_thru.1 (mem_of_mem_erase (mem_filter.1 hN).1)).1).1
          (fun (h : z = a) => (mem_sdiff.1 hz1).2 (by rw [h]; exact (mem_filter.1 ha).1))
          (mem_sdiff.1 hz1).1 (mem_thru.1 (mem_of_mem_erase (mem_filter.1 hM).1)).2
          (mem_sdiff.1 hz2).1 (mem_thru.1 (mem_of_mem_erase (mem_filter.1 hN).1)).2)
      have hsub : (AncK5 a).biUnion (fun M => M \ L) ⊆ K5 := fun z hz => by
        obtain ⟨M, hM, hzM⟩ := mem_biUnion.1 hz; exact (mem_filter.1 hM).2 hzM
      have h2 : 2 * (AncK5 a).card ≤ ((AncK5 a).biUnion (fun M => M \ L)).card := by
        rw [card_biUnion hpd]
        have hs := card_nsmul_le_sum (AncK5 a) (fun M => (M \ L).card) 2 fun M hM =>
          two_sdiff g (mem_union_left _ (mem_thru.1 (mem_of_mem_erase (mem_filter.1 hM).1)).1)
        change (AncK5 a).card * 2 ≤ _ at hs; omega
      have := h2.trans ((card_le_card hsub).trans_eq hK5_5); omega
    have hge10 : 10 ≤ ∑ a ∈ Used, (AncK5 a).card := by
      have hdisj : (Used : Set P).PairwiseDisjoint AncK5 := fun a ha b hb hab => by
        rw [Function.onFun, disjoint_left]; intro M h1 h2
        exact hab (hAnc_uniq M (mem_thru.1 (mem_of_mem_erase (mem_filter.1 h1).1)).1 a b (mem_filter.1 ha).1 (mem_filter.1 hb).1
          (mem_thru.1 (mem_of_mem_erase (mem_filter.1 h1).1)).2 (mem_thru.1 (mem_of_mem_erase (mem_filter.1 h2).1)).2)
      rw [← card_biUnion hdisj]
      have h10 : (K5.powersetCard 2).card = 10 := by rw [card_powersetCard, hK5_5]; decide
      rw [← h10]; refine countVia (K5.powersetCard 2) (Used.biUnion AncK5) (fun e M => M \ L = e) ?_ (fun _ _ _ _ _ _ h1 h2 => h1.symm.trans h2)
      intro e he; obtain ⟨hsub, hc2⟩ := mem_powersetCard.1 he; obtain ⟨u, w, huw, rfl⟩ := card_eq_two.1 hc2
      have huK := hsub (mem_insert_self _ _); have hwK := hsub (mem_insert_of_mem (mem_singleton_self _))
      obtain ⟨M, hM, hMeq⟩ := hpair_HY u (mem_of_mem_erase huK) w (mem_of_mem_erase hwK) huw
      rcases mem_union.1 hM with hMA | hMO
      · obtain ⟨a, haU, hMa⟩ := hAnc_get M (mem_of_mem_erase hMA)
        exact ⟨M, mem_biUnion.2 ⟨a, haU, mem_filter.2 ⟨mem_erase.2 ⟨ne_of_mem_erase hMA, hMa⟩, hMeq.symm ▸ hsub⟩⟩, hMeq⟩
      · exfalso
        have hvin : v ∈ ({u, w} : Finset P) := hMeq ▸ mem_sdiff.2 ⟨hall M hMO, (mem_sdiff.1 (mem_of_mem_erase hv)).2⟩
        rcases mem_insert.1 hvin with h' | h'; exact ne_of_mem_erase huK h'.symm; exact ne_of_mem_erase hwK (mem_singleton.1 h').symm
    have hup : ∑ a ∈ Used, (AncK5 a).card ≤ 2 * Used.card := by
      calc ∑ a ∈ Used, (AncK5 a).card ≤ ∑ _a ∈ Used, 2 := sum_le_sum hle2
        _ = 2 * Used.card := by rw [sum_const]; change Used.card * 2 = _; omega
    omega
  have finish_m2 : ∀ (y1 : P) (hy1 : y1 ∈ Y.erase y0) (E1 E2 : Line), E1 ∈ OutY → E2 ∈ OutY →
      y1 ∉ E1 → y1 ∉ E2 → Disjoint E1 E2 →
      (∀ x ∈ PiY, x = y1 ∨ x ∈ E1 ∨ x ∈ E2) →
      (∀ x ∈ Y, r F L a0 = 3 → o F L x = 5 → ({a0, x} : Line) ∈ F → x ≠ y1) →
      EFL13Completion.Colorable F := fun y1 hy1 E1 E2 hE1 hE2 hyE1 hyE2 hdisj hcov hx1ne => by
    have hE1s := out_sdiff (mem_filter.1 hE1).1; have hE2s := out_sdiff (mem_filter.1 hE2).1
    have hE1sub : E1 ⊆ Y.erase y1 := fun z hz => mem_erase.2 ⟨fun h => hyE1 (h ▸ hz), (mem_filter.1 hE1).2 (hE1s.symm ▸ hz)⟩
    have hE2sub : E2 ⊆ Y.erase y1 := fun z hz => mem_erase.2 ⟨fun h => hyE2 (h ▸ hz), (mem_filter.1 hE2).2 (hE2s.symm ▸ hz)⟩
    refine type2a_finish_le1 g hL h6 hS6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 hR3y_le4 y1 hy1 {E1, E2}
      (fun M hM => by rcases mem_insert.1 hM with rfl | hM; exact hE1; rw [mem_singleton.1 hM]; exact hE2)
      (fun M hM => by rcases mem_insert.1 hM with rfl | hM; exact hyE1; rw [mem_singleton.1 hM]; exact hyE2)
      (fun A hA B hB hne => by
        rcases mem_insert.1 hA with h1 | h1 <;> rcases mem_insert.1 hB with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · rw [h1, mem_singleton.1 h2]; exact hdisj
        · rw [mem_singleton.1 h1, h2]; exact hdisj.symm
        · exact absurd ((mem_singleton.1 h1).trans (mem_singleton.1 h2).symm) hne)
      (fun a haL hra1 x hxY haxF hgt => by
        rcases hcov x (mem_filter.2 ⟨hxY, a, haL, hra1, haxF, hgt⟩) with h | h | h
        · exact Or.inl h
        · exact Or.inr ⟨E1, mem_insert_self _ _, h⟩
        · exact Or.inr ⟨E2, mem_insert_of_mem (mem_singleton_self _), h⟩)
      hx1ne (fun _ => by
        have hsub : ((D6 F L).erase xStar).filter (fun z => z ≠ y1 ∧ ∀ M ∈ ({E1, E2} : Finset Line), z ∉ M) ⊆ (Y.erase y1) \ (E1 ∪ E2) := fun z hz => by
          refine mem_sdiff.2 ⟨mem_erase.2 ⟨(mem_filter.1 hz).2.1, erase_subset_erase xStar (filter_subset _ _) (mem_filter.1 hz).1⟩, fun h => ?_⟩
          rcases mem_union.1 h with h1 | h2
          · exact (mem_filter.1 hz).2.2 E1 (mem_insert_self _ _) h1
          · exact (mem_filter.1 hz).2.2 E2 (mem_insert_of_mem (mem_singleton_self _)) h2
        have hc : ((Y.erase y1) \ (E1 ∪ E2)).card = 1 := by
          rw [card_sdiff_of_subset (union_subset hE1sub hE2sub), card_erase_of_mem (mem_of_mem_erase hy1), hY6,
              card_union_of_disjoint hdisj, ← hE1s, ← hE2s, hOutY_two E1 hE1, hOutY_two E2 hE2]
        exact (card_le_card hsub).trans_eq hc)
  by_cases hex1 : ∃ x1 ∈ Y, r F L a0 = 3 ∧ o F L x1 = 5 ∧ ({a0, x1} : Line) ∈ F
  · obtain ⟨x1, hx1Y, hra03, ho5x1, ha0x1F⟩ := hex1
    obtain ⟨_, _, M1, _, hx1M1, hM1_2, hx1_out⟩ := type2a_o5_props g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 hx1Y ho5x1
    obtain ⟨E2, hE2, hx1notE2⟩ := hnot_star x1 hx1Y
    have hE2s := out_sdiff (mem_filter.1 hE2).1; have hE2_2 := hOutY_two E2 hE2
    have hE2subY : E2 ⊆ Y := hE2s ▸ (mem_filter.1 hE2).2
    have hpos : 0 < ((Y.erase x1 \ E2) \ (M1 \ L)).card := by
      have h1 : (Y.erase x1 \ E2).card = 3 := by
        rw [card_sdiff_of_subset (fun z hz => mem_erase.2 ⟨fun (h : z = x1) => hx1notE2 (by rw [← h]; exact hz), hE2subY hz⟩), card_erase_of_mem hx1Y, hY6, ← hE2s, hE2_2]
      have h2 : ((Y.erase x1 \ E2) ∩ (M1 \ L)).card ≤ 1 := by
        have hsub : (Y.erase x1 \ E2) ∩ (M1 \ L) ⊆ (M1 \ L).erase x1 := fun z hz =>
          mem_erase.2 ⟨ne_of_mem_erase (mem_sdiff.1 (mem_inter.1 hz).1).1, (mem_inter.1 hz).2⟩
        have hx1in : x1 ∈ M1 \ L := mem_sdiff.2 ⟨hx1M1, (mem_sdiff.1 (mem_of_mem_erase hx1Y)).2⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hx1in, hM1_2])
      have := card_sdiff_add_card_inter (Y.erase x1 \ E2) (M1 \ L); omega
    obtain ⟨q, hqS⟩ := card_pos.1 hpos
    have hqY : q ∈ Y := mem_of_mem_erase (mem_sdiff.1 (mem_sdiff.1 hqS).1).1
    have hqx1 : q ≠ x1 := ne_of_mem_erase (mem_sdiff.1 (mem_sdiff.1 hqS).1).1
    have hqnotE2 : q ∉ E2 := (mem_sdiff.1 (mem_sdiff.1 hqS).1).2
    have hqnotM1 : q ∉ M1 := fun h => (mem_sdiff.1 hqS).2 (mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase hqY)).2⟩)
    have hE1 : ({x1, q} : Line) ∈ OutY := hx1_out q hqY hqnotM1
    have hdisj : Disjoint ({x1, q} : Line) E2 := disjoint_left.2 fun z h1 h2 => by
      rcases mem_insert.1 h1 with rfl | h1; exact hx1notE2 h2; exact hqnotE2 ((mem_singleton.1 h1) ▸ h2)
    have hU4 : (({x1, q} : Line) ∪ E2).card = 4 := by rw [card_union_of_disjoint hdisj, card_pair hqx1.symm, ← hE2s, hE2_2]
    have hUsub : ({x1, q} : Line) ∪ E2 ⊆ Y := union_subset (fun z hz => by rcases mem_insert.1 hz with rfl | hz; exact hx1Y; rw [mem_singleton.1 hz]; exact hqY) hE2subY
    have hR2 : (Y \ (({x1, q} : Line) ∪ E2)).card = 2 := by rw [card_sdiff_of_subset hUsub, hY6, hU4]
    obtain ⟨y1, hy1S, hy1ne0⟩ := exists_mem_ne (s := Y \ (({x1, q} : Line) ∪ E2)) (by omega) y0
    have hy1not1 : y1 ∉ ({x1, q} : Line) := fun h => (mem_sdiff.1 hy1S).2 (mem_union_left _ h)
    have hy1not2 : y1 ∉ E2 := fun h => (mem_sdiff.1 hy1S).2 (mem_union_right _ h)
    have hx1_mem_Pi : x1 ∈ PiY := mem_filter.2 ⟨hx1Y, a0, ha0L, by omega, ha0x1F, by omega⟩
    exact finish_m2 y1 (mem_erase.2 ⟨hy1ne0, (mem_sdiff.1 hy1S).1⟩) {x1, q} E2 hE1 hE2 hy1not1 hy1not2 hdisj
      (fun x hx => Or.inr (Or.inl (by rw [card_le_one.1 hPi_le1 x hx x1 hx1_mem_Pi]; exact mem_insert_self _ _)))
      (fun x hx _ ho5' ha0x h => hy1not1 (by rw [← h, card_le_one.1 hPi_le1 x (mem_filter.2 ⟨hx, a0, ha0L, by omega, ha0x, by omega⟩) x1 hx1_mem_Pi]; exact mem_insert_self _ _))
  · -- Geen x1_copy: vind een willekeurige 2-matching {E1, E2} ⊆ OutY (want |OutY| ≥ 4 en geen ster)!
    push Not at hex1
    have hex_m2 : ∃ E1 ∈ OutY, ∃ E2 ∈ OutY, Disjoint E1 E2 := by
      by_contra hno; push Not at hno
      obtain ⟨E1, hE1⟩ := card_pos.1 (by omega : 0 < OutY.card)
      obtain ⟨u1, v1, huv, hE1eq⟩ := card_eq_two.1 (hOutY_two E1 hE1)
      have huY := (mem_filter.1 hE1).2 (hE1eq.symm ▸ mem_insert_self _ _)
      have hvY := (mem_filter.1 hE1).2 (hE1eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      obtain ⟨E2, hE2, huE2⟩ := hnot_star u1 huY
      obtain ⟨E3, hE3, hvE3⟩ := hnot_star v1 hvY
      have hvE2 : v1 ∈ E2 := by
        obtain ⟨p, hp1, hp2⟩ := not_disjoint_iff.1 (hno E1 hE1 E2 hE2)
        have hp1' : p ∈ ({u1, v1} : Finset P) := hE1eq ▸ mem_sdiff.2 ⟨hp1, disjoint_left.1 (mem_filter.1 (mem_filter.1 hE1).1).2 hp1⟩
        rcases mem_insert.1 hp1' with h | h; exact absurd (h ▸ hp2) huE2; exact (mem_singleton.1 h) ▸ hp2
      have huE3 : u1 ∈ E3 := by
        obtain ⟨p, hp1, hp3⟩ := not_disjoint_iff.1 (hno E1 hE1 E3 hE3)
        have hp1' : p ∈ ({u1, v1} : Finset P) := hE1eq ▸ mem_sdiff.2 ⟨hp1, disjoint_left.1 (mem_filter.1 (mem_filter.1 hE1).1).2 hp1⟩
        rcases mem_insert.1 hp1' with h | h; exact h ▸ hp3; exact absurd ((mem_singleton.1 h) ▸ hp3) hvE3
      obtain ⟨w1, hw2, hw3⟩ := not_disjoint_iff.1 (hno E2 hE2 E3 hE3)
      have hwL := disjoint_left.1 (mem_filter.1 (mem_filter.1 hE2).1).2 hw2
      have hwu : w1 ≠ u1 := fun h => huE2 (h ▸ hw2); have hwv : w1 ≠ v1 := fun h => hvE3 (h ▸ hw3)
      have hE2eq : E2 \ L = {v1, w1} := (eq_of_subset_of_card_le (fun z hz => by
        rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hvE2, (mem_sdiff.1 (mem_of_mem_erase hvY)).2⟩
        rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hw2, hwL⟩) (by rw [card_pair hwv.symm, hOutY_two E2 hE2])).symm
      have hE3eq : E3 \ L = {u1, w1} := (eq_of_subset_of_card_le (fun z hz => by
        rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨huE3, (mem_sdiff.1 (mem_of_mem_erase huY)).2⟩
        rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hw3, hwL⟩) (by rw [card_pair hwu.symm, hOutY_two E3 hE3])).symm
      have hsub3 : OutY ⊆ {E1, E2, E3} := fun M hM => by
        have hM2 := hOutY_two M hM
        obtain ⟨p1, hp1E, hp1M⟩ := not_disjoint_iff.1 (hno E1 hE1 M hM)
        obtain ⟨p2, hp2E, hp2M⟩ := not_disjoint_iff.1 (hno E2 hE2 M hM)
        obtain ⟨p3, hp3E, hp3M⟩ := not_disjoint_iff.1 (hno E3 hE3 M hM)
        have h1' : p1 ∈ ({u1, v1} : Finset P) := hE1eq ▸ mem_sdiff.2 ⟨hp1E, disjoint_left.1 (mem_filter.1 (mem_filter.1 hE1).1).2 hp1E⟩
        have h2' : p2 ∈ ({v1, w1} : Finset P) := hE2eq ▸ mem_sdiff.2 ⟨hp2E, disjoint_left.1 (mem_filter.1 (mem_filter.1 hE2).1).2 hp2E⟩
        have h3' : p3 ∈ ({u1, w1} : Finset P) := hE3eq ▸ mem_sdiff.2 ⟨hp3E, disjoint_left.1 (mem_filter.1 (mem_filter.1 hE3).1).2 hp3E⟩
        have hM_eq : ∀ E ∈ OutY, ∀ a b : P, a ≠ b → a ∈ M → b ∈ M → a ∈ E → b ∈ E → M = E := fun E hE a b hab haM hbM haE hbE =>
          g.eq (mem_filter.1 (mem_filter.1 hM).1).1 (mem_filter.1 (mem_filter.1 hE).1).1 hab haM hbM haE hbE
        rcases mem_insert.1 h1' with h1e | h1'
        · rcases mem_insert.1 h2' with h2e | h2'
          · exact mem_insert_self _ _ |> fun h => (hM_eq E1 hE1 u1 v1 huv (h1e ▸ hp1M) (h2e ▸ hp2M) (mem_sdiff.1 (hE1eq.symm ▸ mem_insert_self _ _)).1 (mem_sdiff.1 (hE1eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1) ▸ h
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)) |> fun h =>
              (hM_eq E3 hE3 u1 w1 hwu.symm (h1e ▸ hp1M) ((mem_singleton.1 h2') ▸ hp2M) (mem_sdiff.1 (hE3eq.symm ▸ mem_insert_self _ _)).1 (mem_sdiff.1 (hE3eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1) ▸ h
        · rcases mem_insert.1 h3' with h3e | h3'
          · exact mem_insert_self _ _ |> fun h => (hM_eq E1 hE1 u1 v1 huv (h3e ▸ hp3M) ((mem_singleton.1 h1') ▸ hp1M) (mem_sdiff.1 (hE1eq.symm ▸ mem_insert_self _ _)).1 (mem_sdiff.1 (hE1eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1) ▸ h
          · exact mem_insert_of_mem (mem_insert_self _ _) |> fun h =>
              (hM_eq E2 hE2 v1 w1 hwv.symm ((mem_singleton.1 h1') ▸ hp1M) ((mem_singleton.1 h3') ▸ hp3M) (mem_sdiff.1 (hE2eq.symm ▸ mem_insert_self _ _)).1 (mem_sdiff.1 (hE2eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1) ▸ h
      have hle3 : OutY.card ≤ 3 := (card_le_card hsub3).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1))
      omega
    obtain ⟨E1, hE1, E2, hE2, hdisj⟩ := hex_m2
    have hE1s := out_sdiff (mem_filter.1 hE1).1; have hE2s := out_sdiff (mem_filter.1 hE2).1
    have hUsub : E1 ∪ E2 ⊆ Y := union_subset (hE1s ▸ (mem_filter.1 hE1).2) (hE2s ▸ (mem_filter.1 hE2).2)
    have hR2 : (Y \ (E1 ∪ E2)).card = 2 := by
      rw [card_sdiff_of_subset hUsub, hY6, card_union_of_disjoint hdisj, ← hE1s, ← hE2s, hOutY_two E1 hE1, hOutY_two E2 hE2]
    by_cases hPi_out : ∃ p ∈ PiY, p ∉ E1 ∧ p ∉ E2
    · obtain ⟨p, hpP, hp1, hp2⟩ := hPi_out
      exact finish_m2 p (mem_erase.2 ⟨fun h => hy0notPi (h ▸ hpP), (mem_filter.1 hpP).1⟩) E1 E2 hE1 hE2 hp1 hp2 hdisj
        (fun x hx => Or.inl (card_le_one.1 hPi_le1 x hx p hpP)) (fun x hx h3 h5 hax => absurd hax (hex1 x hx h3 h5))
    · push Not at hPi_out
      obtain ⟨y1, hy1S, hy1ne0⟩ := exists_mem_ne (s := Y \ (E1 ∪ E2)) (by omega) y0
      exact finish_m2 y1 (mem_erase.2 ⟨hy1ne0, (mem_sdiff.1 hy1S).1⟩) E1 E2 hE1 hE2
        (fun h => (mem_sdiff.1 hy1S).2 (mem_union_left _ h)) (fun h => (mem_sdiff.1 hy1S).2 (mem_union_right _ h)) hdisj
        (fun x hx => by by_cases h1 : x ∈ E1; exact Or.inr (Or.inl h1); exact Or.inr (Or.inr (hPi_out x hx h1)))
        (fun x hx h3 h5 hax => absurd hax (hex1 x hx h3 h5))

/-- Tak II (Type 2A): `|S₆| = 0`, uniek verankerde 2-lijn `M* = {a₀, x*, y₀} ∈ Anc F L` met `o(x*) = 5`
en minstens één 3-anker `a₁ ∈ L \ {a₀}` — volledig 13-kleurbaar. -/
theorem type2a_colorable {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6) (hS6 : (S6 F L).card = 0)
    {xStar y0 a0 : P} (hxStarL : xStar ∉ L) (hy0L : y0 ∉ L) (hxy0 : xStar ≠ y0) (ha0L : a0 ∈ L)
    (hMstar : ({a0, xStar, y0} : Line) ∈ Anc F L) (ho5 : o F L xStar = 5)
    (hR3y_ne : ((L.erase a0).filter (fun a => r F L a = 3)).Nonempty) :
    EFL13Completion.Colorable F := by
  classical
  let Y := (univ \ L).erase xStar
  let OutY := (Out F L).filter (fun M => M \ L ⊆ Y)
  let Mstar : Line := {a0, xStar, y0}
  let D6Y := (D6 F L).erase xStar
  let R3y := (L.erase a0).filter (fun a => r F L a = 3)
  let PiY := Y.filter (fun x => ∃ a ∈ L, 1 ≤ r F L a ∧ ({a, x} : Line) ∈ F ∧ 6 < r F L a + o F L x)
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hxStarL⟩), card_outside_seven h6]
  have hy0Y : y0 ∈ Y := mem_erase.2 ⟨hxy0.symm, mem_sdiff.2 ⟨mem_univ _, hy0L⟩⟩
  have hR3y_le5 : R3y.card ≤ 5 := (card_le_card (filter_subset _ _)).trans (by rw [card_erase_of_mem ha0L, h6])
  -- 1. Geval |R3y| = 5 (u = 0, 1-factorisatie van K₆):
  by_cases hR3y5 : R3y.card = 5
  · exact type2a_r3y_eq5_colorable g hL h6 hS6 hxStarL hy0L hxy0 ha0L hMstar ho5 hR3y5
  have hR3y_le4 : R3y.card ≤ 4 := by omega
  obtain ⟨a1, ha1⟩ := hR3y_ne
  obtain ⟨hthruX, _, _, _⟩ := type2a_xstar_struct g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5
  obtain ⟨hr_le3, _⟩ := type2a_r_le3 g hL h6 hxStarL hy0L hxy0 ha0L hMstar hthruX
  -- 2. Geval |{p ∈ Y | o(p) = 5}| ≥ 2: 2-matching + y1 dekt HEEL Y.erase y0 (|remD6| ≤ 1 voor alle u)!
  by_cases ho5_ge2 : 2 ≤ (Y.filter (fun p => o F L p = 5)).card
  · obtain ⟨hra0_le2, y1, hy1, E1, hE1, E2, hE2, hy1E1, hy1E2, hdisj, hEqY5⟩ :=
      type2a_o5_ge2_cover g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 ho5_ge2
    refine type2a_finish_le1 g hL h6 hS6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 hR3y_le4 y1 hy1 {E1, E2}
      (fun M hM => by rcases mem_insert.1 hM with rfl | hM; exact hE1; rw [mem_singleton.1 hM]; exact hE2)
      (fun M hM => by rcases mem_insert.1 hM with rfl | hM; exact hy1E1; rw [mem_singleton.1 hM]; exact hy1E2)
      (fun A hA B hB hne => by
        rcases mem_insert.1 hA with h1 | h1 <;> rcases mem_insert.1 hB with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · rw [h1, mem_singleton.1 h2]; exact hdisj
        · rw [mem_singleton.1 h1, h2]; exact hdisj.symm
        · exact absurd ((mem_singleton.1 h1).trans (mem_singleton.1 h2).symm) hne)
      (fun a haL hra1 x hxY haxF hgt => by
        have hxy0' : x ≠ y0 := fun h => by
          have ha1L := mem_of_mem_erase (mem_filter.1 ha1).1; have ha1ne := ne_of_mem_erase (mem_filter.1 ha1).1
          obtain ⟨hEqY1, _, _⟩ := type2a_r3_partition g hL h6 hxStarL ha0L hMstar hthruX ha1L ha1ne (mem_filter.1 ha1).2
          change _ = Y at hEqY1
          obtain ⟨Ma1, hMa1, hyM⟩ := mem_biUnion.1 (hEqY1.symm ▸ hy0Y)
          have hneM : Mstar ≠ Ma1 := fun hM => by
            have ha1M : a1 ∈ Mstar := by rw [hM]; exact (mem_thru.1 hMa1).2
            exact (mem_filter.1 hMstar).2.1 (g.eq (mem_filter.1 hMstar).1 hL ha1ne ha1M (mem_insert_self _ _) ha1L ha0L)
          have h2anc : 2 ≤ (thru (Anc F L) y0).card := by
            rw [← card_pair hneM]; apply card_le_card; intro N hN
            rcases mem_insert.1 hN with rfl | hN; exact mem_thru.2 ⟨hMstar, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩
            rw [mem_singleton.1 hN]; exact mem_thru.2 ⟨(mem_thru.1 hMa1).1, (mem_sdiff.1 hyM).1⟩
          have hb := outside_budget g hy0L; rw [card_outside_seven h6] at hb
          have hr3 := hr_le3 a haL; rw [h] at hgt haxF
          have hne_a0 : a ≠ a0 := fun ha => not_pair g hMstar ha0L hy0L (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) (ha ▸ haxF)
          have hr_le2 : r F L a ≤ 2 := by
            by_contra hgt'; have hr3a : r F L a = 3 := by omega
            obtain ⟨hEqYa, _, _⟩ := type2a_r3_partition g hL h6 hxStarL ha0L hMstar hthruX haL hne_a0 hr3a
            change _ = Y at hEqYa
            obtain ⟨Ma, hMa, hyMa⟩ := mem_biUnion.1 (hEqYa.symm ▸ hy0Y)
            exact not_pair g (mem_thru.1 hMa).1 haL hy0L (mem_thru.1 hMa).2 (mem_sdiff.1 hyMa).1 haxF
          omega
        have hxU : x ∈ insert y1 (E1 ∪ E2) := hEqY5.symm ▸ mem_erase.2 ⟨hxy0', hxY⟩
        rcases mem_insert.1 hxU with rfl | hxU; exact Or.inl rfl
        rcases mem_union.1 hxU with h1 | h2
        · exact Or.inr ⟨E1, mem_insert_self _ _, h1⟩
        · exact Or.inr ⟨E2, mem_insert_of_mem (mem_singleton_self _), h2⟩)
      (fun _ _ h3 _ _ => by omega)
      (fun _ => by
        have hsub : D6Y.filter (fun z => z ≠ y1 ∧ ∀ M ∈ ({E1, E2} : Finset Line), z ∉ M) ⊆ {y0} := fun z hz => by
          by_contra hne
          have hzY : z ∈ Y := erase_subset_erase xStar (filter_subset _ _) (mem_filter.1 hz).1
          have hzU : z ∈ insert y1 (E1 ∪ E2) := hEqY5.symm ▸ mem_erase.2 ⟨fun h => hne (mem_singleton.2 h), hzY⟩
          rcases mem_insert.1 hzU with h | hzU; exact (mem_filter.1 hz).2.1 h
          rcases mem_union.1 hzU with h1 | h2
          · exact (mem_filter.1 hz).2.2 E1 (mem_insert_self _ _) h1
          · exact (mem_filter.1 hz).2.2 E2 (mem_insert_of_mem (mem_singleton_self _)) h2
        exact (card_le_card hsub).trans (by rw [card_singleton]))
  -- 3. Geval |{p ∈ Y | o(p) = 5}| ≤ 1 ⇒ |PiY| ≤ 1 en y0 ∉ PiY!
  have ho5_le1 : (Y.filter (fun p => o F L p = 5)).card ≤ 1 := by omega
  obtain ⟨hPi_le1, hy0notPi, hPichar⟩ := type2a_pi_at_most_one g hL h6 hS6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 ho5_le1
  change PiY.card ≤ 1 at hPi_le1; change y0 ∉ PiY at hy0notPi
  change ∀ x ∈ PiY, o F L x = 5 ∨ (r F L a0 = 3 ∧ o F L x = 4 ∧ ({a0, x} : Line) ∈ F) at hPichar
  -- Standaardkeuze (y1, M0) voor |PiY| ≤ 1 (dekt PiY en voldoet aan hx1_not_y1):
  have hbasic_y1_m0 : ∃ y1 ∈ Y.erase y0, ∃ M0 ⊆ OutY, (∀ M ∈ M0, y1 ∉ M) ∧
      (∀ A ∈ M0, ∀ B ∈ M0, A ≠ B → Disjoint A B) ∧
      (∀ x ∈ PiY, x = y1 ∨ ∃ M ∈ M0, x ∈ M) ∧
      (∀ x ∈ Y, r F L a0 = 3 → o F L x = 5 → ({a0, x} : Line) ∈ F → x ≠ y1) := by
    by_cases hex1 : ∃ x1 ∈ Y, r F L a0 = 3 ∧ o F L x1 = 5 ∧ ({a0, x1} : Line) ∈ F
    · obtain ⟨x1, hx1Y, hra03, ho5x1, ha0x1F⟩ := hex1
      obtain ⟨hx1ne0, _, Mp, hMpa, _, hMp2, hout⟩ := type2a_o5_props g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 hx1Y ho5x1
      obtain ⟨q, hqS⟩ := card_pos.1 (by
        have hsub : Mp \ L ⊆ Y := fun z hz => by
          have ha1L := mem_of_mem_erase (mem_filter.1 ha1).1; have ha1ne := ne_of_mem_erase (mem_filter.1 ha1).1
          obtain ⟨hEqY1, _, _⟩ := type2a_r3_partition g hL h6 hxStarL ha0L hMstar hthruX ha1L ha1ne (mem_filter.1 ha1).2
          change _ = Y at hEqY1
          exact hEqY1 ▸ mem_biUnion.2 ⟨Mp, hMpa, hz⟩
        rw [card_sdiff_of_subset hsub, hY6, hMp2]; omega : 0 < (Y \ (Mp \ L)).card)
      have hqY : q ∈ Y := (mem_sdiff.1 hqS).1
      have hqnotMp : q ∉ Mp := fun h => (mem_sdiff.1 hqS).2 (mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase hqY)).2⟩)
      have hO : ({x1, q} : Line) ∈ OutY := hout q hqY hqnotMp
      obtain ⟨y1, hy1S⟩ := card_pos.1 (by
        have h1 : (Y.erase y0).card = 5 := by rw [card_erase_of_mem hy0Y, hY6]
        have h2 : ({x1, q} : Finset P).card ≤ 2 := (card_insert_le _ _).trans (by simp)
        have := card_sdiff_add_card_inter (Y.erase y0) {x1, q}
        have := card_le_card (inter_subset_right (s₁ := Y.erase y0) (s₂ := {x1, q})); omega : 0 < ((Y.erase y0) \ {x1, q}).card)
      have hx1Pi : x1 ∈ PiY := mem_filter.2 ⟨hx1Y, a0, ha0L, by omega, ha0x1F, by omega⟩
      refine ⟨y1, (mem_sdiff.1 hy1S).1, {{x1, q}}, singleton_subset_iff.2 hO,
        fun M hM => (mem_singleton.1 hM) ▸ (mem_sdiff.1 hy1S).2,
        fun A hA B hB hne => absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne,
        fun x hx => Or.inr ⟨{x1, q}, mem_singleton_self _, by rw [card_le_one.1 hPi_le1 x hx x1 hx1Pi]; exact mem_insert_self _ _⟩,
        fun x hx _ ho5' ha0x h => (mem_sdiff.1 hy1S).2 (by rw [← h, card_le_one.1 hPi_le1 x (mem_filter.2 ⟨hx, a0, ha0L, by omega, ha0x, by omega⟩) x1 hx1Pi]; exact mem_insert_self _ _)⟩
    · push Not at hex1
      by_cases hP0 : PiY.card = 0
      · obtain ⟨y1, hy1⟩ := card_pos.1 (by rw [card_erase_of_mem hy0Y, hY6]; omega : 0 < (Y.erase y0).card)
        exact ⟨y1, hy1, ∅, empty_subset _, fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _),
          fun x hx => absurd (card_pos.2 ⟨x, hx⟩) (by omega), fun x hx h3 h5 hax => absurd hax (hex1 x hx h3 h5)⟩
      · obtain ⟨p, hpEq⟩ := card_eq_one.1 (by omega : PiY.card = 1)
        have hpP : p ∈ PiY := hpEq ▸ mem_singleton_self p
        exact ⟨p, mem_erase.2 ⟨fun h => hy0notPi (h ▸ hpP), (mem_filter.1 hpP).1⟩, ∅, empty_subset _,
          fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _),
          fun x hx => Or.inl (mem_singleton.1 (hpEq ▸ hx)), fun x hx h3 h5 hax => absurd hax (hex1 x hx h3 h5)⟩
  -- 3A. Geval u = 0:
  by_cases hu0 : u F L = 0
  · obtain ⟨y1, hy1, M0, hM0s, hM0n, hM0p, hM0c, hx1n⟩ := hbasic_y1_m0
    exact type2a_finish_le1 g hL h6 hS6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 hR3y_le4 y1 hy1 M0 hM0s hM0n hM0p
      (fun a haL hra1 x hxY haxF hgt => hM0c x (mem_filter.2 ⟨hxY, a, haL, hra1, haxF, hgt⟩)) hx1n (fun h => by omega)
  -- 3B. Geval u = 1:
  by_cases hu1 : u F L = 1
  · rcases type2a_d6y_le3_or_eq6 g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5 with hDle3 | hD6all
    · obtain ⟨y1, hy1, M0, hM0s, hM0n, hM0p, hM0c, hx1n⟩ := hbasic_y1_m0
      exact type2a_finish_u1 g hL h6 hS6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 hR3y_le4 hu1 y1 hy1 M0 hM0s hM0n hM0p
        (fun a haL hra1 x hxY haxF hgt => hM0c x (mem_filter.2 ⟨hxY, a, haL, hra1, haxF, hgt⟩)) hx1n
        ((card_le_card (filter_subset _ _)).trans hDle3)
    · -- D6Y = Y (H_Y = K₆): |AncY| ≤ 2 + 4*3 = 14 < 15 ⇒ OutY.Nonempty; elk {E0} + y1 geeft |remD6| = 3!
      let Used := L.filter (fun a => 0 < r F L a)
      let AncY := (Anc F L).erase Mstar
      change (D6 F L).erase xStar = Y at hD6all
      have hUsed5 : Used.card = 5 := by
        have hU6 : Used.card ≤ 6 := (card_le_card (filter_subset _ _)).trans_eq h6
        unfold u at hu1; change 6 - Used.card = 1 at hu1; omega
      have ha0U : a0 ∈ Used := mem_filter.2 ⟨ha0L, card_pos.2 ⟨Mstar, mem_thru.2 ⟨hMstar, mem_insert_self _ _⟩⟩⟩
      have hAnc_get : ∀ M ∈ Anc F L, ∃ a ∈ Used, M ∈ thru (Anc F L) a := fun M hMA => by
        obtain ⟨a, haM, haL⟩ := not_disjoint_iff.1 (mem_filter.1 hMA).2.2.1
        exact ⟨a, mem_filter.2 ⟨haL, card_pos.2 ⟨M, mem_thru.2 ⟨hMA, haM⟩⟩⟩, mem_thru.2 ⟨hMA, haM⟩⟩
      have hAncY_le14 : AncY.card ≤ 14 := by
        have hsub : AncY ⊆ (thru (Anc F L) a0).erase Mstar ∪ (Used.erase a0).biUnion (fun a => thru (Anc F L) a) := fun M hM => by
          obtain ⟨a, haU, hMa⟩ := hAnc_get M (mem_of_mem_erase hM)
          by_cases haa0 : a = a0; exact mem_union_left _ (mem_erase.2 ⟨ne_of_mem_erase hM, haa0 ▸ hMa⟩)
          exact mem_union_right _ (mem_biUnion.2 ⟨a, mem_erase.2 ⟨haa0, haU⟩, hMa⟩)
        have h1 : ((thru (Anc F L) a0).erase Mstar).card ≤ 2 := by
          rw [card_erase_of_mem (mem_thru.2 ⟨hMstar, mem_insert_self _ _⟩)]; have := hr_le3 a0 ha0L; unfold r at this; omega
        have h2 : ((Used.erase a0).biUnion (fun a => thru (Anc F L) a)).card ≤ 12 := by
          calc ((Used.erase a0).biUnion (fun a => thru (Anc F L) a)).card
              ≤ ∑ a ∈ Used.erase a0, (thru (Anc F L) a).card := card_biUnion_le
            _ ≤ ∑ _a ∈ Used.erase a0, 3 := sum_le_sum fun a ha => hr_le3 a (mem_filter.1 (mem_of_mem_erase ha)).1
            _ = (Used.erase a0).card * 3 := by rw [sum_const]; rfl
            _ ≤ 12 := by rw [card_erase_of_mem ha0U]; omega
        exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2))
      have hOutY_pos : 0 < OutY.card := by
        have h15 : (Y.powersetCard 2).card = 15 := by rw [card_powersetCard, hY6]; decide
        have hle : 15 ≤ (AncY ∪ OutY).card := by
          rw [← h15]; refine countVia (Y.powersetCard 2) (AncY ∪ OutY) (fun e M => M \ L = e) ?_ (fun _ _ _ _ _ _ h1 h2 => h1.symm.trans h2)
          intro e he; obtain ⟨hsub, hc2⟩ := mem_powersetCard.1 he; obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hc2
          obtain ⟨N, hNH, hNL, hNeq⟩ := d6_pair_line g h6 (mem_of_mem_erase (hD6all.symm ▸ hsub (mem_insert_self _ _)))
            (mem_sdiff.1 (mem_of_mem_erase (hsub (mem_insert_of_mem (mem_singleton_self _))))).2 huv
          have hsubY : N \ L ⊆ Y := by rw [hNeq]; exact hsub
          rcases hp_cases hNH with rfl | hA | hO
          · exact absurd rfl hNL
          · exact ⟨N, mem_union_left _ (mem_erase.2 ⟨fun h => ne_of_mem_erase (hsubY (mem_sdiff.2 ⟨h ▸ mem_insert_of_mem (mem_insert_self _ _), hxStarL⟩)) rfl, hA⟩), hNeq⟩
          · exact ⟨N, mem_union_right _ (mem_filter.2 ⟨hO, hsubY⟩), hNeq⟩
        have := hle.trans (card_union_le _ _); omega
      have finish_u1_e : ∀ (y1 : P) (hy1 : y1 ∈ Y.erase y0) (E0 : Line), E0 ∈ OutY → y1 ∉ E0 →
          (∀ x ∈ PiY, x = y1 ∨ x ∈ E0) →
          (∀ x ∈ Y, r F L a0 = 3 → o F L x = 5 → ({a0, x} : Line) ∈ F → x ≠ y1) →
          EFL13Completion.Colorable F := fun y1 hy1 E0 hE0 hy1E0 hcov hx1n => by
        have hE0s := out_sdiff (mem_filter.1 hE0).1
        have hE02 : 2 ≤ E0.card := by rw [← hE0s]; exact two_sdiff g (mem_union_right _ (mem_filter.1 hE0).1)
        have hE0sub : E0 ⊆ Y.erase y1 := fun z hz => mem_erase.2 ⟨fun h => hy1E0 (h ▸ hz), (mem_filter.1 hE0).2 (hE0s.symm ▸ hz)⟩
        refine type2a_finish_u1 g hL h6 hS6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 hR3y_le4 hu1 y1 hy1 {E0}
          (singleton_subset_iff.2 hE0) (fun M hM => (mem_singleton.1 hM) ▸ hy1E0)
          (fun A hA B hB hne => absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne)
          (fun a haL hra1 x hxY haxF hgt => by rcases hcov x (mem_filter.2 ⟨hxY, a, haL, hra1, haxF, hgt⟩) with h | h; exact Or.inl h; exact Or.inr ⟨E0, mem_singleton_self _, h⟩)
          hx1n ?_
        have hsub : D6Y.filter (fun z => z ≠ y1 ∧ ∀ M ∈ ({E0} : Finset Line), z ∉ M) ⊆ (Y.erase y1) \ E0 := fun z hz =>
          mem_sdiff.2 ⟨mem_erase.2 ⟨(mem_filter.1 hz).2.1, erase_subset_erase xStar (filter_subset _ _) (mem_filter.1 hz).1⟩, (mem_filter.1 hz).2.2 E0 (mem_singleton_self _)⟩
        have hc : ((Y.erase y1) \ E0).card ≤ 3 := by rw [card_sdiff_of_subset hE0sub, card_erase_of_mem (mem_of_mem_erase hy1), hY6]; omega
        exact (card_le_card hsub).trans hc
      by_cases hex1 : ∃ x1 ∈ Y, r F L a0 = 3 ∧ o F L x1 = 5 ∧ ({a0, x1} : Line) ∈ F
      · obtain ⟨x1, hx1Y, hra03, ho5x1, ha0x1F⟩ := hex1
        obtain ⟨_, _, Mp, hMpa, _, hMp2, hout⟩ := type2a_o5_props g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 hx1Y ho5x1
        have hMpsub : Mp \ L ⊆ Y := fun z hz => by
          have ha1L := mem_of_mem_erase (mem_filter.1 ha1).1; have ha1ne := ne_of_mem_erase (mem_filter.1 ha1).1
          obtain ⟨hEqY1, _, _⟩ := type2a_r3_partition g hL h6 hxStarL ha0L hMstar hthruX ha1L ha1ne (mem_filter.1 ha1).2
          change _ = Y at hEqY1
          exact hEqY1 ▸ mem_biUnion.2 ⟨Mp, hMpa, hz⟩
        obtain ⟨q, hqS⟩ := card_pos.1 (by rw [card_sdiff_of_subset hMpsub, hY6, hMp2]; omega : 0 < (Y \ (Mp \ L)).card)
        have hqY := (mem_sdiff.1 hqS).1
        have hO : ({x1, q} : Line) ∈ OutY := hout q hqY fun h => (mem_sdiff.1 hqS).2 (mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase hqY)).2⟩)
        obtain ⟨y1, hy1S⟩ := card_pos.1 (by
          have h1 : (Y.erase y0).card = 5 := by rw [card_erase_of_mem hy0Y, hY6]
          have h2 : ({x1, q} : Finset P).card ≤ 2 := (card_insert_le _ _).trans (by simp)
          have := card_sdiff_add_card_inter (Y.erase y0) {x1, q}
          have := card_le_card (inter_subset_right (s₁ := Y.erase y0) (s₂ := {x1, q})); omega : 0 < ((Y.erase y0) \ {x1, q}).card)
        have hx1Pi : x1 ∈ PiY := mem_filter.2 ⟨hx1Y, a0, ha0L, by omega, ha0x1F, by omega⟩
        exact finish_u1_e y1 (mem_sdiff.1 hy1S).1 {x1, q} hO (mem_sdiff.1 hy1S).2
          (fun x hx => Or.inr (by rw [card_le_one.1 hPi_le1 x hx x1 hx1Pi]; exact mem_insert_self _ _))
          (fun x hx _ ho5' ha0x h => (mem_sdiff.1 hy1S).2 (by rw [← h, card_le_one.1 hPi_le1 x (mem_filter.2 ⟨hx, a0, ha0L, by omega, ha0x, by omega⟩) x1 hx1Pi]; exact mem_insert_self _ _))
      · push Not at hex1
        obtain ⟨E0, hE0⟩ := card_pos.1 hOutY_pos
        have hE0s := out_sdiff (mem_filter.1 hE0).1
        have hE02 : E0.card = 2 := by
          obtain ⟨u, hu⟩ := card_pos.1 (by have := two_sdiff g (mem_union_right _ (mem_filter.1 hE0).1); omega : 0 < (E0 \ L).card)
          rw [← hE0s]; exact d6_all_pairs g h6 (mem_of_mem_erase (hD6all.symm ▸ (mem_filter.1 hE0).2 hu))
            (out_subset_hp g (mem_filter.1 hE0).1) (fun h => by have := two_sdiff g (mem_union_right _ (mem_filter.1 hE0).1); rw [h, sdiff_self] at this; simp at this) (mem_sdiff.1 hu).1
        by_cases hPi_out : ∃ p ∈ PiY, p ∉ E0
        · obtain ⟨p, hpP, hpE0⟩ := hPi_out
          exact finish_u1_e p (mem_erase.2 ⟨fun h => hy0notPi (h ▸ hpP), (mem_filter.1 hpP).1⟩) E0 hE0 hpE0
            (fun x hx => Or.inl (card_le_one.1 hPi_le1 x hx p hpP)) (fun x hx h3 h5 hax => absurd hax (hex1 x hx h3 h5))
        · push Not at hPi_out
          obtain ⟨y1, hy1S⟩ := card_pos.1 (by
            have h1 : (Y.erase y0).card = 5 := by rw [card_erase_of_mem hy0Y, hY6]
            have := card_sdiff_add_card_inter (Y.erase y0) E0
            have := card_le_card (inter_subset_right (s₁ := Y.erase y0) (s₂ := E0)); omega : 0 < ((Y.erase y0) \ E0).card)
          exact finish_u1_e y1 (mem_sdiff.1 hy1S).1 E0 hE0 (mem_sdiff.1 hy1S).2
            (fun x hx => Or.inr (hPi_out x hx)) (fun x hx h3 h5 hax => absurd hax (hex1 x hx h3 h5))
  -- 3C. Geval u ≥ 2!
  have hu_ge2 : 2 ≤ u F L := by omega
  rcases type2a_d6y_le3_or_eq6 g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5 with hDle3 | hD6all
  · -- |D6Y| ≤ 3:
    change D6Y.card ≤ 3 at hDle3
    by_cases hDle1 : D6Y.card ≤ 1
    · obtain ⟨y1, hy1, M0, hM0s, hM0n, hM0p, hM0c, hx1n⟩ := hbasic_y1_m0
      exact type2a_finish_le1 g hL h6 hS6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 hR3y_le4 y1 hy1 M0 hM0s hM0n hM0p
        (fun a haL hra1 x hxY haxF hgt => hM0c x (mem_filter.2 ⟨hxY, a, haL, hra1, haxF, hgt⟩)) hx1n
        (fun _ => (card_le_card (filter_subset _ _)).trans hDle1)
    · -- 2 ≤ |D6Y| ≤ 3!
      have hDge2 : 2 ≤ D6Y.card := by omega
      have finish_e1 : ∀ (y1 : P) (hy1 : y1 ∈ Y.erase y0) (E0 : Line), E0 ∈ OutY → y1 ∉ E0 →
          (∀ x ∈ PiY, x = y1 ∨ x ∈ E0) →
          (∀ x ∈ Y, r F L a0 = 3 → o F L x = 5 → ({a0, x} : Line) ∈ F → x ≠ y1) →
          (D6Y.filter (fun z => z ≠ y1 ∧ z ∉ E0)).card ≤ 1 → EFL13Completion.Colorable F :=
        fun y1 hy1 E0 hE0 hy1E0 hcov hx1n hrem1 =>
          type2a_finish_le1 g hL h6 hS6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 hR3y_le4 y1 hy1 {E0}
            (singleton_subset_iff.2 hE0) (fun M hM => (mem_singleton.1 hM) ▸ hy1E0)
            (fun A hA B hB hne => absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne)
            (fun a haL hra1 x hxY haxF hgt => by rcases hcov x (mem_filter.2 ⟨hxY, a, haL, hra1, haxF, hgt⟩) with h | h; exact Or.inl h; exact Or.inr ⟨E0, mem_singleton_self _, h⟩)
            hx1n (fun _ => by
              have hEq : D6Y.filter (fun z => z ≠ y1 ∧ ∀ M ∈ ({E0} : Finset Line), z ∉ M) = D6Y.filter (fun z => z ≠ y1 ∧ z ∉ E0) := by
                ext z; simp [mem_filter]
              rw [hEq]; exact hrem1)
      -- Subgeval i: x1_copy bestaat (x1 ∈ D6Y, o(x1) = 5, {a0, x1} ∈ F):
      by_cases hex1 : ∃ x1 ∈ Y, r F L a0 = 3 ∧ o F L x1 = 5 ∧ ({a0, x1} : Line) ∈ F
      · obtain ⟨x1, hx1Y, hra03, ho5x1, ha0x1F⟩ := hex1
        obtain ⟨hx1ne0, hx1D, Mp, hMpa, hx1Mp_mem, hMp2, hout⟩ := type2a_o5_props g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 hx1Y ho5x1
        have hx1D6Y : x1 ∈ D6Y := mem_erase.2 ⟨ne_of_mem_erase hx1Y, hx1D⟩
        have hx1Pi : x1 ∈ PiY := mem_filter.2 ⟨hx1Y, a0, ha0L, by omega, ha0x1F, by omega⟩
        by_cases hD2 : D6Y.card = 2
        · have hMpsub : Mp \ L ⊆ Y := fun z hz => by
            have ha1L := mem_of_mem_erase (mem_filter.1 ha1).1; have ha1ne := ne_of_mem_erase (mem_filter.1 ha1).1
            obtain ⟨hEqY1, _, _⟩ := type2a_r3_partition g hL h6 hxStarL ha0L hMstar hthruX ha1L ha1ne (mem_filter.1 ha1).2
            change _ = Y at hEqY1
            exact hEqY1 ▸ mem_biUnion.2 ⟨Mp, hMpa, hz⟩
          obtain ⟨q, hqS⟩ := card_pos.1 (by rw [card_sdiff_of_subset hMpsub, hY6, hMp2]; omega : 0 < (Y \ (Mp \ L)).card)
          have hqY := (mem_sdiff.1 hqS).1
          have hO : ({x1, q} : Line) ∈ OutY := hout q hqY fun h => (mem_sdiff.1 hqS).2 (mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase hqY)).2⟩)
          obtain ⟨y1, hy1S⟩ := card_pos.1 (by
            have h1 : (Y.erase y0).card = 5 := by rw [card_erase_of_mem hy0Y, hY6]
            have h2 : ({x1, q} : Finset P).card ≤ 2 := (card_insert_le _ _).trans (by simp)
            have := card_sdiff_add_card_inter (Y.erase y0) {x1, q}
            have := card_le_card (inter_subset_right (s₁ := Y.erase y0) (s₂ := {x1, q})); omega : 0 < ((Y.erase y0) \ {x1, q}).card)
          exact finish_e1 y1 (mem_sdiff.1 hy1S).1 {x1, q} hO (mem_sdiff.1 hy1S).2
            (fun x hx => Or.inr (by rw [card_le_one.1 hPi_le1 x hx x1 hx1Pi]; exact mem_insert_self _ _))
            (fun x hx _ ho5' ha0x h => (mem_sdiff.1 hy1S).2 (by rw [← h, card_le_one.1 hPi_le1 x (mem_filter.2 ⟨hx, a0, ha0L, by omega, ha0x, by omega⟩) x1 hx1Pi]; exact mem_insert_self _ _))
            ((card_le_card (show D6Y.filter (fun z => z ≠ y1 ∧ z ∉ ({x1, q} : Line)) ⊆ D6Y.erase x1 from fun z hz =>
              mem_erase.2 ⟨fun h => (mem_filter.1 hz).2.2 (h ▸ mem_insert_self _ _), (mem_filter.1 hz).1⟩)).trans (by rw [card_erase_of_mem hx1D6Y, hD2]))
        · -- |D6Y| = 3: D6Y.erase x1 heeft 2 punten, hoogstens 1 ligt in Mp \ L ⇒ ∃ d1 ∈ D6Y.erase x1 met {x1, d1} ∈ OutY!
          have hD3 : D6Y.card = 3 := by omega
          have hpos : 0 < ((D6Y.erase x1) \ (Mp \ L)).card := by
            have h1 : (D6Y.erase x1).card = 2 := by rw [card_erase_of_mem hx1D6Y, hD3]
            have h2 : ((D6Y.erase x1) ∩ (Mp \ L)).card ≤ 1 := by
              have hx1Mp : x1 ∈ Mp \ L := mem_sdiff.2 ⟨hx1Mp_mem, (mem_sdiff.1 (mem_of_mem_erase hx1Y)).2⟩
              exact (card_le_card (show (D6Y.erase x1) ∩ (Mp \ L) ⊆ (Mp \ L).erase x1 from fun z hz =>
                mem_erase.2 ⟨ne_of_mem_erase (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩)).trans (by rw [card_erase_of_mem hx1Mp, hMp2])
            have := card_sdiff_add_card_inter (D6Y.erase x1) (Mp \ L); omega
          obtain ⟨d1, hd1S⟩ := card_pos.1 hpos
          have hd1D : d1 ∈ D6Y := mem_of_mem_erase (mem_sdiff.1 hd1S).1
          have hd1ne : d1 ≠ x1 := ne_of_mem_erase (mem_sdiff.1 hd1S).1
          have hd1Y : d1 ∈ Y := erase_subset_erase xStar (filter_subset _ _) hd1D
          have hO : ({x1, d1} : Line) ∈ OutY := hout d1 hd1Y fun h => (mem_sdiff.1 hd1S).2 (mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase hd1Y)).2⟩)
          obtain ⟨y1, hy1S⟩ := card_pos.1 (by
            have h1 : (Y.erase y0).card = 5 := by rw [card_erase_of_mem hy0Y, hY6]
            have h2 : ({x1, d1} : Finset P).card ≤ 2 := (card_insert_le _ _).trans (by simp)
            have := card_sdiff_add_card_inter (Y.erase y0) {x1, d1}
            have := card_le_card (inter_subset_right (s₁ := Y.erase y0) (s₂ := {x1, d1})); omega : 0 < ((Y.erase y0) \ {x1, d1}).card)
          exact finish_e1 y1 (mem_sdiff.1 hy1S).1 {x1, d1} hO (mem_sdiff.1 hy1S).2
            (fun x hx => Or.inr (by rw [card_le_one.1 hPi_le1 x hx x1 hx1Pi]; exact mem_insert_self _ _))
            (fun x hx _ ho5' ha0x h => (mem_sdiff.1 hy1S).2 (by rw [← h, card_le_one.1 hPi_le1 x (mem_filter.2 ⟨hx, a0, ha0L, by omega, ha0x, by omega⟩) x1 hx1Pi]; exact mem_insert_self _ _))
            ((card_le_card (show D6Y.filter (fun z => z ≠ y1 ∧ z ∉ ({x1, d1} : Line)) ⊆ (D6Y.erase x1).erase d1 from fun z hz =>
              mem_erase.2 ⟨fun h => (mem_filter.1 hz).2.2 (h ▸ mem_insert_of_mem (mem_singleton_self _)),
                mem_erase.2 ⟨fun h => (mem_filter.1 hz).2.2 (h ▸ mem_insert_self _ _), (mem_filter.1 hz).1⟩⟩)).trans
              (by rw [card_erase_of_mem (mem_erase.2 ⟨hd1ne, hd1D⟩), card_erase_of_mem hx1D6Y, hD3]))
      -- Geen x1_copy!
      push Not at hex1
      -- Subgeval ii: ∃ x1 ∈ PiY, x1 ∉ D6Y (dus o(x1) = 4, deg_Anc(x1) = 1 ⇒ ∃ d* ∈ D6Y met {x1, d*} ∈ OutY)!
      by_cases hex_outD : ∃ x1 ∈ PiY, x1 ∉ D6Y
      · obtain ⟨x1, hx1P, hx1notD⟩ := hex_outD
        have hx1Y := (mem_filter.1 hx1P).1; have hx1L := (mem_sdiff.1 (mem_of_mem_erase hx1Y)).2
        have ho4 : o F L x1 = 4 := by
          rcases hPichar x1 hx1P with h5 | ⟨_, h4, _⟩
          · exfalso; exact hx1notD (mem_erase.2 ⟨ne_of_mem_erase hx1Y, (type2a_o5_props g hL h6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 hx1Y h5).2.1⟩)
          · exact h4
        have ha1L := mem_of_mem_erase (mem_filter.1 ha1).1; have ha1ne := ne_of_mem_erase (mem_filter.1 ha1).1
        obtain ⟨hEqY1, h2a1, _⟩ := type2a_r3_partition g hL h6 hxStarL ha0L hMstar hthruX ha1L ha1ne (mem_filter.1 ha1).2
        change _ = Y at hEqY1
        obtain ⟨Mx, hMxa, hxMx⟩ := mem_biUnion.1 (hEqY1.symm ▸ hx1Y)
        have hdeg1 : (thru (Anc F L) x1).card = 1 := by
          have hb := outside_budget g hx1L; rw [card_outside_seven h6] at hb
          have hpos : 1 ≤ (thru (Anc F L) x1).card := card_pos.2 ⟨Mx, mem_thru.2 ⟨(mem_thru.1 hMxa).1, (mem_sdiff.1 hxMx).1⟩⟩
          have hne6 : (thru (Anc F L) x1).card + 4 ≠ 6 := fun h => hx1notD (mem_erase.2 ⟨ne_of_mem_erase hx1Y, mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hx1L⟩, by omega⟩⟩)
          omega
        have hposD : 0 < (D6Y \ (Mx \ L)).card := by
          have hle1 : (D6Y ∩ (Mx \ L)).card ≤ 1 := by
            have hsub : D6Y ∩ (Mx \ L) ⊆ (Mx \ L).erase x1 := fun z hz =>
              mem_erase.2 ⟨fun h => hx1notD (h ▸ (mem_inter.1 hz).1), (mem_inter.1 hz).2⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hxMx, h2a1 Mx hMxa])
          have := card_sdiff_add_card_inter D6Y (Mx \ L); omega
        obtain ⟨ds, hdsS⟩ := card_pos.1 hposD
        have hdsD : ds ∈ D6Y := (mem_sdiff.1 hdsS).1
        have hdsY : ds ∈ Y := erase_subset_erase xStar (filter_subset _ _) hdsD
        have hdsne : ds ≠ x1 := fun h => hx1notD (h ▸ hdsD)
        obtain ⟨N, hNH, hNL, hNeq⟩ := d6_pair_line g h6 (mem_of_mem_erase hdsD) hx1L hdsne
        have hNO : N ∈ Out F L := by
          rcases hp_cases hNH with rfl | hA | hO
          · exact absurd rfl hNL
          · exfalso
            have hNMx := card_le_one.1 (le_of_eq hdeg1) N (mem_thru.2 ⟨hA, (mem_sdiff.1 (hNeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩)
              Mx (mem_thru.2 ⟨(mem_thru.1 hMxa).1, (mem_sdiff.1 hxMx).1⟩)
            exact (mem_sdiff.1 hdsS).2 (hNMx ▸ hNeq.symm ▸ mem_insert_self _ _)
          · exact hO
        have hNOY : N ∈ OutY := mem_filter.2 ⟨hNO, by rw [hNeq]; intro z hz; rcases mem_insert.1 hz with rfl | hz; exact hdsY; rw [mem_singleton.1 hz]; exact hx1Y⟩
        have hN_eq : N = {ds, x1} := by rw [← out_sdiff hNO, hNeq]
        by_cases hrem_ne : ((D6Y.erase ds).erase y0).Nonempty
        · obtain ⟨d', hd'⟩ := hrem_ne
          have hd'x1 : d' ≠ x1 := fun h => hx1notD (h ▸ mem_of_mem_erase (mem_of_mem_erase hd'))
          have hd'notN : d' ∉ N := by rw [hN_eq]; simp [ne_of_mem_erase (mem_of_mem_erase hd'), hd'x1]
          exact finish_e1 d' (mem_erase.2 ⟨ne_of_mem_erase hd', erase_subset_erase xStar (filter_subset _ _) (mem_of_mem_erase (mem_of_mem_erase hd'))⟩)
            N hNOY hd'notN (fun x hx => Or.inr (by rw [card_le_one.1 hPi_le1 x hx x1 hx1P, hN_eq]; exact mem_insert_of_mem (mem_singleton_self _)))
            (fun x hx h3 h5 hax => absurd hax (hex1 x hx h3 h5))
            ((card_le_card (show D6Y.filter (fun z => z ≠ d' ∧ z ∉ N) ⊆ (D6Y.erase ds).erase d' from fun z hz =>
              mem_erase.2 ⟨(mem_filter.1 hz).2.1, mem_erase.2 ⟨fun h => (mem_filter.1 hz).2.2 (hN_eq.symm ▸ h ▸ mem_insert_self _ _), (mem_filter.1 hz).1⟩⟩)).trans
              (by rw [card_erase_of_mem (mem_of_mem_erase hd'), card_erase_of_mem hdsD]; omega))
        · rw [not_nonempty_iff_eq_empty] at hrem_ne
          obtain ⟨y1, hy1S⟩ := card_pos.1 (by
            have h1 : (Y.erase y0).card = 5 := by rw [card_erase_of_mem hy0Y, hY6]
            have h2 : N.card = 2 := by rw [hN_eq, card_pair hdsne]
            have := card_sdiff_add_card_inter (Y.erase y0) N
            have := card_le_card (inter_subset_right (s₁ := Y.erase y0) (s₂ := N)); omega : 0 < ((Y.erase y0) \ N).card)
          exact finish_e1 y1 (mem_sdiff.1 hy1S).1 N hNOY (mem_sdiff.1 hy1S).2
            (fun x hx => Or.inr (by rw [card_le_one.1 hPi_le1 x hx x1 hx1P, hN_eq]; exact mem_insert_of_mem (mem_singleton_self _)))
            (fun x hx h3 h5 hax => absurd hax (hex1 x hx h3 h5))
            ((card_le_card (show D6Y.filter (fun z => z ≠ y1 ∧ z ∉ N) ⊆ {y0} from fun z hz => by
              by_contra hne
              exact notMem_empty z (hrem_ne ▸ mem_erase.2 ⟨fun h => hne (mem_singleton.2 h),
                mem_erase.2 ⟨fun h => (mem_filter.1 hz).2.2 (hN_eq.symm ▸ h ▸ mem_insert_self _ _), (mem_filter.1 hz).1⟩⟩))).trans (by rw [card_singleton]))
      -- Subgeval iii: PiY ⊆ D6Y (en |PiY| ≤ 1, geen x1_copy)!
      push Not at hex_outD
      by_cases hD2 : D6Y.card = 2
      · -- |D6Y| = 2: kies y1 ∈ PiY (of anders ∈ D6Y.erase y0), M0 = ∅ → |remD6| = 1!
        have hex_y1 : ∃ y1 ∈ D6Y.erase y0, ∀ x ∈ PiY, x = y1 := by
          by_cases hP0 : PiY.card = 0
          · obtain ⟨y1, hy1⟩ := card_pos.1 (by
              have := card_sdiff_add_card_inter D6Y {y0}
              have := card_le_card (inter_subset_right (s₁ := D6Y) (s₂ := {y0}))
              rw [card_singleton] at this; have hEq : D6Y.erase y0 = D6Y \ {y0} := by ext z; simp only [mem_erase, mem_sdiff, mem_singleton]; exact and_comm
              rw [hEq]; omega : 0 < (D6Y.erase y0).card)
            exact ⟨y1, hy1, fun x hx => absurd (card_pos.2 ⟨x, hx⟩) (by omega)⟩
          · obtain ⟨p, hpEq⟩ := card_eq_one.1 (by omega : PiY.card = 1)
            have hpP : p ∈ PiY := hpEq ▸ mem_singleton_self p
            exact ⟨p, mem_erase.2 ⟨fun h => hy0notPi (h ▸ hpP), hex_outD p hpP⟩, fun x hx => mem_singleton.1 (hpEq ▸ hx)⟩
        obtain ⟨y1, hy1D, hy1Pi⟩ := hex_y1
        exact type2a_finish_le1 g hL h6 hS6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 hR3y_le4 y1
          (mem_erase.2 ⟨ne_of_mem_erase hy1D, erase_subset_erase xStar (filter_subset _ _) (mem_of_mem_erase hy1D)⟩)
          ∅ (empty_subset _) (fun _ h => absurd h (notMem_empty _)) (fun _ h => absurd h (notMem_empty _))
          (fun a haL hra1 x hxY haxF hgt => Or.inl (hy1Pi x (mem_filter.2 ⟨hxY, a, haL, hra1, haxF, hgt⟩)))
          (fun x hx h3 h5 hax => absurd hax (hex1 x hx h3 h5))
          (fun _ => (card_le_card (show D6Y.filter (fun z => z ≠ y1 ∧ ∀ M ∈ (∅ : Finset Line), z ∉ M) ⊆ D6Y.erase y1 from fun z hz =>
            mem_erase.2 ⟨(mem_filter.1 hz).2.1, (mem_filter.1 hz).1⟩)).trans (by rw [card_erase_of_mem (mem_of_mem_erase hy1D), hD2]))
      · -- |D6Y| = 3: 12 paren raken D6Y > 11 ≥ |AncY| ⇒ ∃ E0 ∈ OutY die D6Y raakt!
        have hD3 : D6Y.card = 3 := by omega
        let Used := L.filter (fun a => 0 < r F L a)
        let AncY := (Anc F L).erase Mstar
        have hUsed_le4 : Used.card ≤ 4 := by
          have hU6 : Used.card ≤ 6 := (card_le_card (filter_subset _ _)).trans_eq h6
          unfold u at hu_ge2; change 2 ≤ 6 - Used.card at hu_ge2; omega
        have ha0U : a0 ∈ Used := mem_filter.2 ⟨ha0L, card_pos.2 ⟨Mstar, mem_thru.2 ⟨hMstar, mem_insert_self _ _⟩⟩⟩
        have hAnc_get : ∀ M ∈ Anc F L, ∃ a ∈ Used, M ∈ thru (Anc F L) a := fun M hMA => by
          obtain ⟨a, haM, haL⟩ := not_disjoint_iff.1 (mem_filter.1 hMA).2.2.1
          exact ⟨a, mem_filter.2 ⟨haL, card_pos.2 ⟨M, mem_thru.2 ⟨hMA, haM⟩⟩⟩, mem_thru.2 ⟨hMA, haM⟩⟩
        have hAncY_le11 : AncY.card ≤ 11 := by
          have hsub : AncY ⊆ (thru (Anc F L) a0).erase Mstar ∪ (Used.erase a0).biUnion (fun a => thru (Anc F L) a) := fun M hM => by
            obtain ⟨a, haU, hMa⟩ := hAnc_get M (mem_of_mem_erase hM)
            by_cases haa0 : a = a0; exact mem_union_left _ (mem_erase.2 ⟨ne_of_mem_erase hM, haa0 ▸ hMa⟩)
            exact mem_union_right _ (mem_biUnion.2 ⟨a, mem_erase.2 ⟨haa0, haU⟩, hMa⟩)
          have h1 : ((thru (Anc F L) a0).erase Mstar).card ≤ 2 := by
            rw [card_erase_of_mem (mem_thru.2 ⟨hMstar, mem_insert_self _ _⟩)]; have := hr_le3 a0 ha0L; unfold r at this; omega
          have h2 : ((Used.erase a0).biUnion (fun a => thru (Anc F L) a)).card ≤ 9 := by
            calc ((Used.erase a0).biUnion (fun a => thru (Anc F L) a)).card
                ≤ ∑ a ∈ Used.erase a0, (thru (Anc F L) a).card := card_biUnion_le
              _ ≤ ∑ _a ∈ Used.erase a0, 3 := sum_le_sum fun a ha => hr_le3 a (mem_filter.1 (mem_of_mem_erase ha)).1
              _ = (Used.erase a0).card * 3 := by rw [sum_const]; rfl
              _ ≤ 9 := by rw [card_erase_of_mem ha0U]; omega
          exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2))
        have hex_E0 : ∃ E0 ∈ OutY, ∃ d0 ∈ D6Y, d0 ∈ E0 := by
          by_contra hno; push Not at hno
          let Tpts := Y \ D6Y
          have hD6Y_sub : D6Y ⊆ Y := erase_subset_erase xStar (filter_subset _ _)
          have hTpts3 : Tpts.card = 3 := by rw [card_sdiff_of_subset hD6Y_sub, hY6, hD3]
          have h12 : (Y.powersetCard 2 \ Tpts.powersetCard 2).card = 12 := by
            rw [card_sdiff_of_subset (powersetCard_mono sdiff_subset), card_powersetCard, hY6, card_powersetCard, hTpts3]; decide
          have hle : 12 ≤ AncY.card := by
            rw [← h12]; refine countVia (Y.powersetCard 2 \ Tpts.powersetCard 2) AncY (fun e M => M \ L = e) ?_ (fun _ _ _ _ _ _ h1 h2 => h1.symm.trans h2)
            intro e he; obtain ⟨hY2, hnotT⟩ := mem_sdiff.1 he
            obtain ⟨hsub, hc2⟩ := mem_powersetCard.1 hY2; obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hc2
            have huY := hsub (mem_insert_self _ _); have hvY := hsub (mem_insert_of_mem (mem_singleton_self _))
            have hDhit : u ∈ D6Y ∨ v ∈ D6Y := by
              by_contra hnot; push Not at hnot
              exact hnotT (mem_powersetCard.2 ⟨fun z hz => by
                rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨huY, hnot.1⟩
                rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hvY, hnot.2⟩, card_pair huv⟩)
            have hexN : ∃ N ∈ Hp F L, N ≠ L ∧ N \ L = {u, v} := by
              rcases hDhit with huD | hvD
              · exact d6_pair_line g h6 (mem_of_mem_erase huD) (mem_sdiff.1 (mem_of_mem_erase hvY)).2 huv
              · obtain ⟨N, hNH, hNL, hNeq⟩ := d6_pair_line g h6 (mem_of_mem_erase hvD) (mem_sdiff.1 (mem_of_mem_erase huY)).2 huv.symm
                exact ⟨N, hNH, hNL, by rw [hNeq, pair_comm]⟩
            obtain ⟨N, hNH, hNL, hNeq⟩ := hexN
            have hNsubY : N \ L ⊆ Y := by rw [hNeq]; exact hsub
            rcases hp_cases hNH with rfl | hA | hO
            · exact absurd rfl hNL
            · exact ⟨N, mem_erase.2 ⟨fun h => ne_of_mem_erase (hNsubY (mem_sdiff.2 ⟨h ▸ mem_insert_of_mem (mem_insert_self _ _), hxStarL⟩)) rfl, hA⟩, hNeq⟩
            · exfalso
              have hNOY : N ∈ OutY := mem_filter.2 ⟨hO, hNsubY⟩
              rcases hDhit with huD | hvD
              · exact hno N hNOY u huD (mem_sdiff.1 (hNeq.symm ▸ mem_insert_self _ _)).1
              · exact hno N hNOY v hvD (mem_sdiff.1 (hNeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
          omega
        obtain ⟨E0, hE0, d0, hd0D, hd0E0⟩ := hex_E0
        have hE0s := out_sdiff (mem_filter.1 hE0).1
        have hE02 : (E0 \ L).card = 2 := d6_all_pairs g h6 (mem_of_mem_erase hd0D) (out_subset_hp g (mem_filter.1 hE0).1)
          (fun h => by have := two_sdiff g (mem_union_right _ (mem_filter.1 hE0).1); rw [h, sdiff_self] at this; simp at this) hd0E0
        obtain ⟨w0, hw0ML, hw0ne⟩ := exists_mem_ne (s := E0 \ L) (by omega) d0
        have hE0_eq : E0 = {d0, w0} := by
          rw [← hE0s]; exact (eq_of_subset_of_card_le (fun z hz => by
            rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hd0E0, (mem_sdiff.1 (mem_of_mem_erase (erase_subset_erase xStar (filter_subset _ _) hd0D))).2⟩
            rw [mem_singleton.1 hz]; exact hw0ML) (by rw [card_pair hw0ne.symm, hE02])).symm
        by_cases hPi_out : ∃ p ∈ PiY, p ∉ E0
        · obtain ⟨p, hpP, hpnotE0⟩ := hPi_out
          have hpD : p ∈ D6Y := hex_outD p hpP
          have hpne0 : p ≠ d0 := fun h => hpnotE0 (h ▸ hd0E0)
          exact finish_e1 p (mem_erase.2 ⟨fun h => hy0notPi (h ▸ hpP), (mem_filter.1 hpP).1⟩) E0 hE0 hpnotE0
            (fun x hx => Or.inl (card_le_one.1 hPi_le1 x hx p hpP)) (fun x hx h3 h5 hax => absurd hax (hex1 x hx h3 h5))
            ((card_le_card (show D6Y.filter (fun z => z ≠ p ∧ z ∉ E0) ⊆ (D6Y.erase d0).erase p from fun z hz =>
              mem_erase.2 ⟨(mem_filter.1 hz).2.1, mem_erase.2 ⟨fun h => (mem_filter.1 hz).2.2 (h ▸ hd0E0), (mem_filter.1 hz).1⟩⟩)).trans
              (by rw [card_erase_of_mem (mem_erase.2 ⟨hpne0, hpD⟩), card_erase_of_mem hd0D, hD3]))
        · push Not at hPi_out
          by_cases hw0D : w0 ∈ D6Y
          · obtain ⟨y1, hy1S⟩ := card_pos.1 (by
              have h1 : (Y.erase y0).card = 5 := by rw [card_erase_of_mem hy0Y, hY6]
              have h2 : E0.card = 2 := by rw [hE0_eq, card_pair hw0ne.symm]
              have := card_sdiff_add_card_inter (Y.erase y0) E0
              have := card_le_card (inter_subset_right (s₁ := Y.erase y0) (s₂ := E0)); omega : 0 < ((Y.erase y0) \ E0).card)
            exact finish_e1 y1 (mem_sdiff.1 hy1S).1 E0 hE0 (mem_sdiff.1 hy1S).2
              (fun x hx => Or.inr (hPi_out x hx)) (fun x hx h3 h5 hax => absurd hax (hex1 x hx h3 h5))
              ((card_le_card (show D6Y.filter (fun z => z ≠ y1 ∧ z ∉ E0) ⊆ (D6Y.erase d0).erase w0 from fun z hz =>
                mem_erase.2 ⟨fun h => (mem_filter.1 hz).2.2 (hE0_eq.symm ▸ h ▸ mem_insert_of_mem (mem_singleton_self _)),
                  mem_erase.2 ⟨fun h => (mem_filter.1 hz).2.2 (h ▸ hd0E0), (mem_filter.1 hz).1⟩⟩)).trans
                (by rw [card_erase_of_mem (mem_erase.2 ⟨hw0ne, hw0D⟩), card_erase_of_mem hd0D, hD3]))
          · -- w0 ∉ D6Y: D6Y.erase d0 heeft 2 punten (beide ≠ w0), dus ∃ y1 ∈ (D6Y.erase d0).erase y0 (en y1 ∉ E0)!
            have hpos : 0 < ((D6Y.erase d0).erase y0).card := by
              have h2 : (D6Y.erase d0).card = 2 := by rw [card_erase_of_mem hd0D, hD3]
              have := card_sdiff_add_card_inter (D6Y.erase d0) {y0}
              have := card_le_card (inter_subset_right (s₁ := D6Y.erase d0) (s₂ := {y0}))
              rw [card_singleton] at this; have hEq : (D6Y.erase d0).erase y0 = (D6Y.erase d0) \ {y0} := by ext z; simp only [mem_erase, mem_sdiff, mem_singleton]; exact and_comm
              rw [hEq]; omega
            obtain ⟨y1, hy1⟩ := card_pos.1 hpos
            have hy1D : y1 ∈ D6Y := mem_of_mem_erase (mem_of_mem_erase hy1)
            have hy1ne0 : y1 ≠ d0 := ne_of_mem_erase (mem_of_mem_erase hy1)
            have hy1w0 : y1 ≠ w0 := fun h => hw0D (h ▸ hy1D)
            have hy1notE0 : y1 ∉ E0 := by rw [hE0_eq]; simp [hy1ne0, hy1w0]
            exact finish_e1 y1 (mem_erase.2 ⟨ne_of_mem_erase hy1, erase_subset_erase xStar (filter_subset _ _) hy1D⟩) E0 hE0 hy1notE0
              (fun x hx => Or.inr (hPi_out x hx)) (fun x hx h3 h5 hax => absurd hax (hex1 x hx h3 h5))
              ((card_le_card (show D6Y.filter (fun z => z ≠ y1 ∧ z ∉ E0) ⊆ (D6Y.erase d0).erase y1 from fun z hz =>
                mem_erase.2 ⟨(mem_filter.1 hz).2.1, mem_erase.2 ⟨fun h => (mem_filter.1 hz).2.2 (h ▸ hd0E0), (mem_filter.1 hz).1⟩⟩)).trans
                (by rw [card_erase_of_mem (mem_erase.2 ⟨hy1ne0, hy1D⟩), card_erase_of_mem hd0D, hD3]))
  · -- D6Y = Y (H_Y = K₆) met u ≥ 2!
    exact type2a_u_ge2_d6y_eq6 g hL h6 hS6 hxStarL hy0L hxy0 ha0L hMstar ho5 ha1 hR3y_le4 hu_ge2 hD6all ho5_le1

end EFL13Rank6
