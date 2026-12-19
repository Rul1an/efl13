module
public import EFL13.R6.KPosS6One
public import EFL13.R6.KPosType2B
public import EFL13.R6.KPosType2A
@[expose] public section

/-!
# Volledige sluiting van rang 6 voor alle `K` en `m` (`Rank6`)

Antigravity — Gemini 4 Neon (Extra High), 9 december 2026. Privé en lokaal.

Sluit 100 % van rang 6 (`∃ L ∈ F, L.card = 6`) op 13 punten zonder hypothese op `K` of `m`,
zonder `EnumHyp` en zonder buitenruimtecatalogus:

```lean
theorem EFL13Rank6.rank6_colorable {F : Finset LL.Line} {L : LL.Line}
    (g : LL.Space F) (hL : L ∈ F) (h6 : L.card = 6) :
    EFL13Completion.Colorable F
```

Takverdeling:
1. `K F L = 0` → `EFL13C1Census.k0_colorable`.
2. `K F L > 0` en `|S₆| ≥ 2` → `EFL13Rank6.s6_ge2_colorable` (`KPosS6Ge2`).
3. `K F L > 0` en `|S₆| = 1` → `EFL13Rank6.s6_eq1_colorable` (`KPosS6One`, incl. `K6OneFact`).
4. `K F L > 0` en `|S₆| = 0`:
   Uit `K F L > 0` bestaat een vraagpaar `(a*, x*) ∈ demand F L` met `need a* x* ≥ 2`, dus
   `r(a*) + o(x*) ≥ 8`. Wegens `|S₆| = 0` geldt `r(a*) ≤ 3` en `o(x*) ≤ 5`, dus exact
   `r(a*) = 3` en `o(x*) = 5`, met `deg_Anc(x*) ≤ 1`:
   * `deg_Anc(x*) = 0`: `x*` ligt op een unieke buiten-3-lijn `T* = {x*, u₀, v₀} ∈ Out F L`,
     met `a* ∈ R₃` → `EFL13Rank6.type2b_colorable` (`KPosType2B`).
   * `deg_Anc(x*) = 1`: `x* ∈ D6` ligt op een unieke verankerde 2-lijn `M* = {a₀, x*, y₀} ∈ Anc F L`;
     omdat `¬ covered a* x*` geldt `a* ≠ a₀`, dus `a* ∈ R₃y` → `EFL13Rank6.type2a_colorable` (`KPosType2A`).
-/

namespace EFL13Rank6
open Finset LL EFL13C9Census EFL13K0Census EFL13C1Census

/-- Volledige sluiting van `|S₆| = 0` met `K F L > 0` via Type 2B (`deg_Anc(x*) = 0`)
en Type 2A (`deg_Anc(x*) = 1`). -/
theorem s6_eq0_kpos_colorable {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hS6 : (S6 F L).card = 0) (hKpos : 0 < K F L) :
    EFL13Completion.Colorable F := by
  classical
  -- 1. Vind (a*, x*) ∈ demand F L met need a* x* ≥ 2 ⇒ r(a*) = 3 en o(x*) = 5!
  have hex_dem : ∃ e ∈ demand F L, 2 ≤ need F L e.1 e.2 := by
    by_contra hno; push Not at hno
    have hK0 : K F L = 0 := by
      unfold K
      apply sum_eq_zero; intro e he
      have := hno e he; omega
    omega
  obtain ⟨⟨aStar, xStar⟩, heDem, hneed2⟩ := hex_dem
  obtain ⟨hprod, _, hnotCov⟩ := mem_filter.1 heDem
  obtain ⟨haStarL, hxStarX⟩ := mem_product.1 hprod
  dsimp only at haStarL hxStarX hneed2 hnotCov
  have hxStarL : xStar ∉ L := (mem_sdiff.1 hxStarX).2
  have hra_le3 : r F L aStar ≤ 3 := by have := r_le_of_s6_card g h6 haStarL; omega
  have hb := outside_budget g hxStarL; rw [card_outside_seven h6] at hb
  have ho_le5 : o F L xStar ≤ 5 := by
    have hne6 : o F L xStar ≠ 6 := fun h => absurd (card_pos.2 ⟨xStar, mem_s6.2 ⟨hxStarL, h⟩⟩) (by omega)
    omega
  unfold need at hneed2
  have hra3 : r F L aStar = 3 := by omega
  have ho5 : o F L xStar = 5 := by omega
  have hdeg_le1 : (thru (Anc F L) xStar).card ≤ 1 := by omega
  -- 2. Splits op deg_Anc(x*) ∈ {0, 1}:
  by_cases hdeg0 : (thru (Anc F L) xStar).card = 0
  · -- Type 2B: alle 5 lijnen door x* zijn buitenlijnen en partitioneren (univ \ L).erase x* (kaart 6) ⇒ unieke 3-lijn T*!
    let Ox := thru (Out F L) xStar
    have hOx5 : Ox.card = 5 := ho5
    have hpd : (Ox : Set Line).PairwiseDisjoint (fun M => (M \ L).erase xStar) := fun M hM N hN hne => by
      rw [Function.onFun, disjoint_left]; intro z hz1 hz2
      exact hne (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1
        (ne_of_mem_erase hz1).symm (mem_thru.1 hM).2 (mem_sdiff.1 (mem_of_mem_erase hz1)).1
        (mem_thru.1 hN).2 (mem_sdiff.1 (mem_of_mem_erase hz2)).1)
    have hcov : Ox.biUnion (fun M => (M \ L).erase xStar) = (univ \ L).erase xStar := by
      ext z; simp only [mem_biUnion, mem_erase, mem_sdiff, mem_univ, true_and]; constructor
      · rintro ⟨_, _, hzx, _, hzL⟩; exact ⟨hzx, hzL⟩
      · rintro ⟨hzx, hzL⟩
        obtain ⟨M, hMF, hxM, hzM⟩ := g.complete xStar z hzx.symm
        have hMne : M ≠ L := fun h => hxStarL (h ▸ hxM)
        have h2 : 2 ≤ (M \ L).card := by
          rw [← card_pair hzx.symm]; apply card_le_card; intro w hw
          rcases mem_insert.1 hw with rfl | hw; exact mem_sdiff.2 ⟨hxM, hxStarL⟩; rw [mem_singleton.1 hw]; exact mem_sdiff.2 ⟨hzM, hzL⟩
        have hMO : M ∈ Out F L := by
          rcases hp_cases (mem_filter.2 ⟨hMF, Or.inr h2⟩) with rfl | hA | hO
          · exact absurd rfl hMne
          · exact absurd (card_pos.2 ⟨M, mem_thru.2 ⟨hA, hxM⟩⟩) (by omega)
          · exact hO
        exact ⟨M, mem_thru.2 ⟨hMO, hxM⟩, hzx, hzM, hzL⟩
    have hsum6 : ∑ M ∈ Ox, ((M \ L).erase xStar).card = 6 := by
      rw [← card_biUnion hpd, hcov, card_erase_of_mem hxStarX, card_outside_seven h6]
    have hge1 : ∀ M ∈ Ox, 1 ≤ ((M \ L).erase xStar).card := fun M hM => by
      have h2 := two_sdiff g (mem_union_right _ (mem_thru.1 hM).1)
      rw [card_erase_of_mem (mem_sdiff.2 ⟨(mem_thru.1 hM).2, hxStarL⟩)]; omega
    have hexT : ∃ T ∈ Ox, 2 ≤ ((T \ L).erase xStar).card := by
      by_contra hno; push Not at hno
      have hle : ∑ M ∈ Ox, ((M \ L).erase xStar).card ≤ Ox.card := by
        have hs := sum_le_sum (s := Ox) fun M hM => show ((M \ L).erase xStar).card ≤ 1 by have := hno M hM; omega
        rw [sum_const] at hs; change _ ≤ Ox.card * 1 at hs; omega
      omega
    obtain ⟨T, hTOx, hTge2⟩ := hexT
    have hTle2 : ((T \ L).erase xStar).card ≤ 2 := by
      have hrest : 4 ≤ ∑ M ∈ Ox.erase T, ((M \ L).erase xStar).card := by
        have hs := card_nsmul_le_sum (Ox.erase T) (fun M => ((M \ L).erase xStar).card) 1 fun M hM => hge1 M (mem_of_mem_erase hM)
        change (Ox.erase T).card * 1 ≤ _ at hs; rw [card_erase_of_mem hTOx, hOx5] at hs; omega
      rw [← add_sum_erase _ _ hTOx] at hsum6; omega
    obtain ⟨u0, v0, huv, hT2Eq⟩ := card_eq_two.1 (by omega : ((T \ L).erase xStar).card = 2)
    have hu0m := hT2Eq ▸ mem_insert_self _ _
    have hv0m := hT2Eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hxu : xStar ≠ u0 := (ne_of_mem_erase hu0m).symm
    have hxv : xStar ≠ v0 := (ne_of_mem_erase hv0m).symm
    have hu0L : u0 ∉ L := (mem_sdiff.1 (mem_of_mem_erase hu0m)).2
    have hv0L : v0 ∉ L := (mem_sdiff.1 (mem_of_mem_erase hv0m)).2
    have hTeq : T = {xStar, u0, v0} := by
      rw [← out_sdiff (mem_thru.1 hTOx).1, ← insert_erase (mem_sdiff.2 ⟨(mem_thru.1 hTOx).2, hxStarL⟩), hT2Eq]
    exact type2b_colorable g hL h6 hS6 hxStarL hu0L hv0L hxu hxv huv (hTeq ▸ (mem_thru.1 hTOx).1) ho5
      ⟨aStar, mem_filter.2 ⟨haStarL, hra3⟩⟩
  · -- Type 2A: deg_Anc(x*) = 1 ⇒ x* ∈ D6 op unieke verankerde 2-lijn M* = {a₀, x*, y₀}, met a* ∈ R₃y!
    have hdeg1 : (thru (Anc F L) xStar).card = 1 := by omega
    obtain ⟨Mstar, hMEq⟩ := card_eq_one.1 hdeg1
    have hM_in : Mstar ∈ thru (Anc F L) xStar := hMEq ▸ mem_singleton_self Mstar
    have hMA : Mstar ∈ Anc F L := (mem_thru.1 hM_in).1
    have hxM : xStar ∈ Mstar := (mem_thru.1 hM_in).2
    have hxD6 : xStar ∈ D6 F L := mem_filter.2 ⟨hxStarX, by rw [hdeg1, ho5]⟩
    have hM2 : (Mstar \ L).card = 2 := d6_all_pairs g h6 hxD6
      (mem_filter.2 ⟨(mem_filter.1 hMA).1, Or.inr (two_sdiff g (mem_union_left _ hMA))⟩) (mem_filter.1 hMA).2.1 hxM
    obtain ⟨y0, hy0ML, hxy0'⟩ := exists_mem_ne (s := Mstar \ L) (by omega) xStar
    have hy0L : y0 ∉ L := (mem_sdiff.1 hy0ML).2
    have hxy0 : xStar ≠ y0 := hxy0'.symm
    obtain ⟨a0, ha0M, ha0L⟩ := not_disjoint_iff.1 (mem_filter.1 hMA).2.2.1
    have hMeq : Mstar = {a0, xStar, y0} := by
      have hsub : Mstar ⊆ {a0, xStar, y0} := fun z hz => by
        by_cases hzL : z ∈ L
        · by_contra hne
          have hza0 : z ≠ a0 := fun h => hne (h ▸ mem_insert_self _ _)
          exact (mem_filter.1 hMA).2.1 (g.eq (mem_filter.1 hMA).1 hL hza0 hz ha0M hzL ha0L)
        · have hEq2 : Mstar \ L = {xStar, y0} := (eq_of_subset_of_card_le (fun w hw => by
            rcases mem_insert.1 hw with rfl | hw; exact mem_sdiff.2 ⟨hxM, hxStarL⟩
            rw [mem_singleton.1 hw]; exact hy0ML) (by rw [card_pair hxy0, hM2])).symm
          rcases mem_insert.1 (hEq2 ▸ mem_sdiff.2 ⟨hz, hzL⟩) with rfl | h
          · exact mem_insert_of_mem (mem_insert_self _ _)
          · exact mem_insert_of_mem (mem_insert_of_mem h)
      refine Subset.antisymm hsub fun z hz => ?_
      rcases mem_insert.1 hz with rfl | hz; exact ha0M
      rcases mem_insert.1 hz with rfl | hz; exact hxM
      rw [mem_singleton.1 hz]; exact (mem_sdiff.1 hy0ML).1
    have haStar_ne_a0 : aStar ≠ a0 := fun h => hnotCov ⟨Mstar, hMA, h ▸ ha0M, hxM⟩
    exact type2a_colorable g hL h6 hS6 hxStarL hy0L hxy0 ha0L (hMeq ▸ hMA) ho5
      ⟨aStar, mem_filter.2 ⟨mem_erase.2 ⟨haStar_ne_a0, haStarL⟩, hra3⟩⟩

/-- **Hoofdstelling voor heel rang 6 (`n = 13`):**
Elke lineaire ruimte `F` op 13 punten die minstens één 6-lijn `L ∈ F` bevat, is 13-kleurbaar
(zonder enige hypothese op `K` of `m`, zonder `EnumHyp` en zonder buitenruimtecatalogus). -/
theorem rank6_colorable {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6) :
    EFL13Completion.Colorable F := by
  by_cases hK0 : K F L = 0
  · exact k0_colorable g hL h6 hK0
  · have hKpos : 0 < K F L := by
      have hge0 : 0 ≤ K F L := sum_nonneg fun _ _ => le_max_left _ _
      omega
    by_cases hge2 : 2 ≤ (S6 F L).card
    · exact s6_ge2_colorable g hL h6 hge2
    · by_cases h1 : (S6 F L).card = 1
      · obtain ⟨x0, hx0Eq⟩ := card_eq_one.1 h1
        exact s6_eq1_colorable g hL h6 hx0Eq
      · exact s6_eq0_kpos_colorable g hL h6 (by omega) hKpos

end EFL13Rank6
