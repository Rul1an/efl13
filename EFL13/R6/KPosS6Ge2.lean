module
public import EFL13.R6.H6Bridge
@[expose] public section

/-!
# Tak I (deel 1): `|S₆| ≥ 2` volledig gesloten via `LL.assemble6` (`KPosS6Ge2`)

Antigravity — Gemini 4 Neon (Extra High), 7 december 2026. Privé en lokaal.

Definieert `S6 F L := (univ \ L).filter (fun x => o F L x = 6)` en bewijst onvoorwaardelijk:
1. Basisstructuur van `S6 F L` (`s6_mem_d6`, `s6_no_anc`, `s6_pair_out`, `r_le_of_s6_card`),
   herbruikbaar in `KPosS6One` en `Rank6`.
2. `|S₆| ≥ 4` impliceert `∀ a ∈ L, r F L a ≤ 1`, dus `K F L = 0` (direct via `k0_colorable`).
3. `|S₆| = 3` met `K > 0` forceert `H_X = K₇` (wegens duivenhok op de 4 overige buitenpunten `Y'`)
   en wordt in één keer gesloten door één expliciete 11-kleuring van `K₇` (`0..10`, `γ = 1`).
4. `|S₆| = 2` met `K > 0`: `|Y'| = 5`, `|H_{Y'}| ≤ 10`, `|Pi_{Y'}| ≤ 2`, `|D6 ∩ Y'| ∈ {0, 2, 5}`;
   gesloten met unieke kleuren `{2..11}` op `H_{Y'} \ (M₀ ∪ C_γ)`, `{s₀, s₁}` voor één `R₂`-anker,
   vaste puntdisjuncte 4-bijectie `(f₀, f₁)` voor de overige `≤ 4` `R₂`-ankers, en gulzige
   aanvulling van de ongebruikte sterranden in `{2..12}` (`deg ≤ 9 < 11`).
-/

namespace EFL13Rank6
open Finset LL EFL13C9Census EFL13K0Census EFL13C1Census

/-! ## 1. Definitie en basiseigenschappen van `S6 F L` -/

/-- De buitenpunten met maximale buitengraad `o F L x = 6`. -/
def S6 (F : Finset Line) (L : Line) : Finset P :=
  (univ \ L).filter (fun x => o F L x = 6)

theorem mem_s6 {F : Finset Line} {L : Line} {x : P} :
    x ∈ S6 F L ↔ x ∉ L ∧ o F L x = 6 := by
  simp [S6]

theorem s6_no_anc {F : Finset Line} {L : Line} (g : Space F) (h6 : L.card = 6)
    {x : P} (hx : x ∈ S6 F L) : (thru (Anc F L) x).card = 0 := by
  obtain ⟨hxL, ho6⟩ := mem_s6.1 hx
  have hb := outside_budget g hxL
  rw [card_outside_seven h6] at hb
  omega

theorem s6_not_mem_anc {F : Finset Line} {L : Line} (g : Space F) (h6 : L.card = 6)
    {x : P} (hx : x ∈ S6 F L) {M : Line} (hM : M ∈ Anc F L) : x ∉ M := by
  intro hxM
  have h0 := s6_no_anc g h6 hx
  have hpos : 0 < (thru (Anc F L) x).card := card_pos.2 ⟨M, mem_thru.2 ⟨hM, hxM⟩⟩
  omega

theorem s6_mem_d6 {F : Finset Line} {L : Line} (g : Space F) (h6 : L.card = 6)
    {x : P} (hx : x ∈ S6 F L) : x ∈ D6 F L := by
  obtain ⟨hxL, ho6⟩ := mem_s6.1 hx
  refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hxL⟩, ?_⟩
  rw [s6_no_anc g h6 hx, ho6]

theorem s6_pair_out {F : Finset Line} {L : Line} (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {x y : P} (hx : x ∈ S6 F L) (hyL : y ∉ L) (hxy : x ≠ y) :
    ({x, y} : Line) ∈ Out F L := by
  have hd6 := s6_mem_d6 g h6 hx
  obtain ⟨N, hNH, hNL, hNeq⟩ := d6_pair_line g h6 hd6 hyL hxy
  have hNO : N ∈ Out F L := by
    rcases hp_cases hNH with rfl | hA | hO
    · exact absurd rfl hNL
    · exact absurd (mem_sdiff.1 (hNeq.symm ▸ mem_insert_self _ _)).1 (s6_not_mem_anc g h6 hx hA)
    · exact hO
  have hNpair : N = {x, y} := by rw [← out_sdiff hNO, hNeq]
  exact hNpair ▸ hNO

theorem s6_line_eq_pair {F : Finset Line} {L : Line} (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {x : P} (hx : x ∈ S6 F L) {M : Line} (hM : M ∈ Hp F L) (hxM : x ∈ M) :
    ∃ y ∈ (univ \ L).erase x, M = {x, y} := by
  have hMF : M ∈ F := (mem_filter.1 hM).1
  have hMneL : M ≠ L := fun h => (mem_s6.1 hx).1 (h ▸ hxM)
  have hM2 : 2 ≤ (M \ L).card := by
    rcases hp_cases hM with rfl | hA | hO
    · exact absurd rfl hMneL
    · exact absurd hxM (s6_not_mem_anc g h6 hx hA)
    · exact two_sdiff g (mem_union_right _ hO)
  obtain ⟨y, hyML, hyx⟩ := exists_mem_ne (s := M \ L) (by omega) x
  have hyL : y ∉ L := (mem_sdiff.1 hyML).2
  have hpair := s6_pair_out g hL h6 hx hyL hyx.symm
  have hEq : M = {x, y} := g.eq hMF (mem_filter.1 hpair).1 hyx.symm hxM (mem_sdiff.1 hyML).1
    (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
  exact ⟨y, mem_erase.2 ⟨hyx, mem_sdiff.2 ⟨mem_univ _, hyL⟩⟩, hEq⟩

/-- Elk anker `a ∈ L` plaatst zijn `r(a)` verankerde lijnen (elk met `≥ 2` buitenpunten) paarsgewijs
disjunct binnen `(univ \ L) \ S6 F L`, dus `2 * r F L a + (S6 F L).card ≤ 7`. -/
theorem r_le_of_s6_card {F : Finset Line} {L : Line} (g : Space F) (h6 : L.card = 6)
    {a : P} (ha : a ∈ L) : 2 * r F L a + (S6 F L).card ≤ 7 := by
  let T := thru (Anc F L) a
  have pd : (T : Set Line).PairwiseDisjoint (fun M => M \ L) := by
    intro M hM N hN hne
    rw [Function.onFun, disjoint_left]; intro z hzM hzN
    have hMF := (mem_filter.1 (mem_thru.1 hM).1).1
    have hNF := (mem_filter.1 (mem_thru.1 hN).1).1
    have hza : z ≠ a := fun h => (mem_sdiff.1 hzM).2 (h ▸ ha)
    exact hne (g.eq hMF hNF hza (mem_sdiff.1 hzM).1 (mem_thru.1 hM).2
      (mem_sdiff.1 hzN).1 (mem_thru.1 hN).2)
  have hsub : T.biUnion (fun M => M \ L) ⊆ (univ \ L) \ S6 F L := by
    intro z hz
    obtain ⟨M, hM, hzM⟩ := mem_biUnion.1 hz
    have hMA := (mem_thru.1 hM).1
    refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hzM).2⟩, ?_⟩
    intro hzS6
    exact s6_not_mem_anc g h6 hzS6 hMA (mem_sdiff.1 hzM).1
  have hlow : 2 * r F L a ≤ (T.biUnion (fun M => M \ L)).card := by
    rw [card_biUnion pd]
    have hsum := card_nsmul_le_sum T (fun M => (M \ L).card) 2 (fun M hM =>
      two_sdiff g (mem_union_left _ (mem_thru.1 hM).1))
    change r F L a * 2 ≤ _ at hsum
    omega
  have hup : ((univ \ L) \ S6 F L).card = 7 - (S6 F L).card := by
    rw [card_sdiff_of_subset (show S6 F L ⊆ univ \ L from filter_subset _ _), card_outside_seven h6]
  have hle : (S6 F L).card ≤ 7 := (card_le_card (filter_subset _ _)).trans (by rw [card_outside_seven h6])
  have := hlow.trans (card_le_card hsub)
  omega

/-- Als `r F L a ≤ 1` voor alle `a ∈ L`, dan is `K F L = 0`. -/
theorem k_eq_zero_of_r_le_one {F : Finset Line} {L : Line} (g : Space F) (h6 : L.card = 6)
    (hr1 : ∀ a ∈ L, r F L a ≤ 1) : K F L = 0 := by
  unfold K
  apply sum_eq_zero
  intro e he
  obtain ⟨hprod, _, _⟩ := mem_filter.1 he
  obtain ⟨haL, hxX⟩ := mem_product.1 hprod
  have hr := hr1 e.1 haL
  have ho : o F L e.2 ≤ 6 := by
    have hb := outside_budget g (mem_sdiff.1 hxX).2
    rw [card_outside_seven h6] at hb; omega
  unfold need; omega

/-- Bij `|S6 F L| ≥ 4` geldt altijd `K F L = 0`. -/
theorem k_eq_zero_of_s6_ge4 {F : Finset Line} {L : Line} (g : Space F) (h6 : L.card = 6)
    (hge4 : 4 ≤ (S6 F L).card) : K F L = 0 :=
  k_eq_zero_of_r_le_one g h6 (fun a ha => by have := r_le_of_s6_card g h6 ha; omega)

/-- Als `0 < K F L`, dan bestaat een anker `a ∈ L` met `2 ≤ r F L a`. -/
theorem exists_r_ge_two_of_k_pos {F : Finset Line} {L : Line} (g : Space F) (h6 : L.card = 6)
    (hK : 0 < K F L) : ∃ a ∈ L, 2 ≤ r F L a := by
  by_contra hno; push Not at hno
  have h0 := k_eq_zero_of_r_le_one g h6 (fun a ha => by have := hno a ha; omega)
  omega

/-! ## 2. Hulplemma: directe kleuren-aanroep voor `LL.assemble6` en `EFL13Completion.Colorable` -/

theorem colorable_of_assemble6 {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (c0 : Line → Fin 13) (c0L : c0 L = 0)
    (proper : ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c0 M ≠ c0 N)
    (γ : Fin 13) (γ0 : γ ≠ 0) (pm : P → P)
    (pmX : ∀ a ∈ Unused F L, pm a ∉ L)
    (pminj : ∀ a ∈ Unused F L, ∀ b ∈ Unused F L, pm a = pm b → a = b)
    (G1 : ∀ a ∈ Unused F L, γ ∉ cols F L c0 (pm a))
    (G2 : ∀ a ∈ Unused F L, (thru (Anc F L) (pm a)).card + o F L (pm a) = 6 →
      (0 : Fin 13) ∈ cols F L c0 (pm a))
    (G3 : (Unused F L).Nonempty → ∀ x ∉ L, (thru (Anc F L) x).card + o F L x = 6 →
      (0 : Fin 13) ∈ cols F L c0 x ∨ γ ∈ cols F L c0 x)
    (C1 : ∀ a ∈ L, 1 ≤ r F L a → ∀ x ∉ L, ({a, x} : Line) ∈ F →
      r F L a + o F L x ≤ 6 + (cols F L c0 a ∩ cols F L c0 x).card) :
    EFL13Completion.Colorable F :=
  LL.assemble6 g hL (card_outside_seven h6) c0 c0L proper γ γ0 pm pmX pminj G1 G2 G3 C1

/-- Algemeen `pm`-constructielemma: zodra `G_pm ⊆ univ \ L` minstens `u F L` punten bevat die elk
`γ` mijden en (voor zover in `D6`) kleur `0` zien, bestaat de benodigde injectieve `pm`. -/
theorem exists_pm_of_good_set {F : Finset Line} {L : Line} (h6 : L.card = 6)
    (c0 : Line → Fin 13) (γ : Fin 13) (Gpm : Finset P)
    (hGpm_sub : Gpm ⊆ univ \ L)
    (hGpm_card : u F L ≤ Gpm.card)
    (hGpm_noγ : ∀ x ∈ Gpm, γ ∉ cols F L c0 x)
    (hGpm_zero : ∀ x ∈ Gpm, (thru (Anc F L) x).card + o F L x = 6 →
      (0 : Fin 13) ∈ cols F L c0 x) :
    ∃ pm : P → P,
      (∀ a ∈ Unused F L, pm a ∉ L) ∧
      (∀ a ∈ Unused F L, ∀ b ∈ Unused F L, pm a = pm b → a = b) ∧
      (∀ a ∈ Unused F L, γ ∉ cols F L c0 (pm a)) ∧
      (∀ a ∈ Unused F L, (thru (Anc F L) (pm a)).card + o F L (pm a) = 6 →
        (0 : Fin 13) ∈ cols F L c0 (pm a)) := by
  classical
  obtain ⟨Ppm, hPpm_sub, hPpm_card⟩ := exists_subset_card_eq hGpm_card
  have hcard_eq : Fintype.card ↥(Unused F L) = Fintype.card ↥Ppm := by
    rw [Fintype.card_coe, Fintype.card_coe, unused_card_eq_u h6, hPpm_card]
  let e : ↥(Unused F L) ≃ ↥Ppm := Fintype.equivOfCardEq hcard_eq
  let pm : P → P := fun a => if h : a ∈ Unused F L then (e ⟨a, h⟩).val else a
  have hmem : ∀ a ∈ Unused F L, pm a ∈ Gpm := fun a ha => by
    have : pm a = (e ⟨a, ha⟩).val := dite_eq_left ha
    rw [this]; exact hPpm_sub (e ⟨a, ha⟩).property
  refine ⟨pm,
    fun a ha => (mem_sdiff.1 (hGpm_sub (hmem a ha))).2,
    fun a ha b hb hEq => by
      have ha' : pm a = (e ⟨a, ha⟩).val := dite_eq_left ha
      have hb' : pm b = (e ⟨b, hb⟩).val := dite_eq_left hb
      exact congrArg Subtype.val (e.injective (Subtype.ext (ha'.symm.trans (hEq.trans hb')))),
    fun a ha => hGpm_noγ (pm a) (hmem a ha),
    fun a ha hd => hGpm_zero (pm a) (hmem a ha) hd⟩

/-! ## 3. Geval `|S₆| = 3` met `K > 0` (expliciete 11-kleuring van `K₇`) -/

private def k7S3ColorMat : Fin 7 → Fin 7 → Fin 13
  | 0, 1 => 2 | 1, 0 => 2
  | 2, 3 => 3 | 3, 2 => 3
  | 0, 2 => 4 | 2, 0 => 4
  | 1, 3 => 5 | 3, 1 => 5
  | 0, 3 => 6 | 3, 0 => 6
  | 1, 2 => 7 | 2, 1 => 7
  | 0, 4 => 0 | 4, 0 => 0
  | 1, 4 => 3 | 4, 1 => 3
  | 2, 4 => 5 | 4, 2 => 5
  | 3, 4 => 1 | 4, 3 => 1
  | 0, 5 => 9 | 5, 0 => 9
  | 1, 5 => 0 | 5, 1 => 0
  | 2, 5 => 2 | 5, 2 => 2
  | 3, 5 => 4 | 5, 3 => 4
  | 0, 6 => 5 | 6, 0 => 5
  | 1, 6 => 6 | 6, 1 => 6
  | 2, 6 => 0 | 6, 2 => 0
  | 3, 6 => 2 | 6, 3 => 2
  | 4, 5 => 7 | 5, 4 => 7
  | 4, 6 => 8 | 6, 4 => 8
  | 5, 6 => 10 | 6, 5 => 10
  | _, _ => 11

private theorem k7S3ColorMat_symm : ∀ u v : Fin 7, k7S3ColorMat u v = k7S3ColorMat v u := by decide

private theorem k7S3ColorMat_proper :
    ∀ u v w : Fin 7, u ≠ v → u ≠ w → v ≠ w → k7S3ColorMat u v ≠ k7S3ColorMat u w := by decide

private theorem k7S3ColorMat_k4_inj :
    ∀ u1 v1 u2 v2 : Fin 7,
      u1.val < 4 → v1.val < 4 → u2.val < 4 → v2.val < 4 →
      u1 ≠ v1 → u2 ≠ v2 →
      k7S3ColorMat u1 v1 = k7S3ColorMat u2 v2 →
      (u1 = u2 ∧ v1 = v2) ∨ (u1 = v2 ∧ v1 = u2) := by decide

private theorem k7S3ColorMat_k4_ne_zero :
    ∀ u v : Fin 7, u.val < 4 → v.val < 4 → u ≠ v → k7S3ColorMat u v ≠ 0 := by decide

private theorem k7S3ColorMat_s6_hits_zero :
    ∀ s : Fin 7, 4 ≤ s.val → ∃ u : Fin 7, u ≠ s ∧ k7S3ColorMat u s = 0 := by decide

private theorem k7S3ColorMat_s6_hits_matching :
    ∀ u1 v1 u2 v2 s : Fin 7,
      u1.val < 4 → v1.val < 4 → u2.val < 4 → v2.val < 4 →
      u1 ≠ v1 → u1 ≠ u2 → u1 ≠ v2 → v1 ≠ u2 → v1 ≠ v2 → u2 ≠ v2 →
      4 ≤ s.val →
      ∃ w : Fin 7, w ≠ s ∧
        (k7S3ColorMat w s = k7S3ColorMat u1 v1 ∨ k7S3ColorMat w s = k7S3ColorMat u2 v2) := by
  decide

private theorem k7S3ColorMat_no_gamma_good :
    ∀ u v : Fin 7, u ≠ v → k7S3ColorMat u v = 1 → (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) := by decide

private theorem k7S3ColorMat_good_zero :
    ∀ u : Fin 7, u ≠ 3 → u ≠ 4 → ∃ v : Fin 7, v ≠ u ∧ k7S3ColorMat u v = 0 := by decide

private theorem k7S3ColorMat_cov_01 :
    ∀ u : Fin 7, ∃ v : Fin 7, v ≠ u ∧ (k7S3ColorMat u v = 0 ∨ k7S3ColorMat u v = 1) := by decide

theorem s6_eq3_colorable {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hK : 0 < K F L) (hs3 : (S6 F L).card = 3) :
    EFL13Completion.Colorable F := by
  classical
  -- K > 0 geeft een anker a* met r(a*) = 2; zijn twee lijnen partitioneren Y' = (univ\L)\S6 (4 punten),
  -- dus elke lijn in Y' heeft precies 2 buitenpunten → H_X = K₇!
  obtain ⟨aStar, haStarL, haStar2⟩ := exists_r_ge_two_of_k_pos g h6 hK
  have hr_le2 : ∀ a ∈ L, r F L a ≤ 2 := fun a ha => by
    have := r_le_of_s6_card g h6 ha; omega
  have haStar_eq : r F L aStar = 2 := le_antisymm (hr_le2 aStar haStarL) haStar2
  obtain ⟨M1, M2, hM12, hTa⟩ := card_eq_two.1 haStar_eq
  have hM1A : M1 ∈ Anc F L := (mem_thru.1 (hTa ▸ mem_insert_self _ _)).1
  have hM2A : M2 ∈ Anc F L := (mem_thru.1 (hTa ▸ mem_insert_of_mem (mem_singleton_self _))).1
  have hM1a : aStar ∈ M1 := (mem_thru.1 (hTa ▸ mem_insert_self _ _)).2
  have hM2a : aStar ∈ M2 := (mem_thru.1 (hTa ▸ mem_insert_of_mem (mem_singleton_self _))).2
  let Y' : Finset P := (univ \ L) \ S6 F L
  have hY'4 : Y'.card = 4 := by
    rw [card_sdiff_of_subset (show S6 F L ⊆ univ \ L from filter_subset _ _), card_outside_seven h6, hs3]
  have hM1sub : M1 \ L ⊆ Y' := fun z hz =>
    mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩,
      fun hzS => s6_not_mem_anc g h6 hzS hM1A (mem_sdiff.1 hz).1⟩
  have hM2sub : M2 \ L ⊆ Y' := fun z hz =>
    mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩,
      fun hzS => s6_not_mem_anc g h6 hzS hM2A (mem_sdiff.1 hz).1⟩
  have hM12_disj : Disjoint (M1 \ L) (M2 \ L) := by
    rw [disjoint_left]; intro z hz1 hz2
    have hza : z ≠ aStar := fun h => (mem_sdiff.1 hz1).2 (h ▸ haStarL)
    exact hM12 (g.eq (mem_filter.1 hM1A).1 (mem_filter.1 hM2A).1 hza
      (mem_sdiff.1 hz1).1 hM1a (mem_sdiff.1 hz2).1 hM2a)
  have hM1c : (M1 \ L).card = 2 := by
    have h1 := two_sdiff g (mem_union_left _ hM1A)
    have h2 := two_sdiff g (mem_union_left _ hM2A)
    have hu := card_le_card (union_subset hM1sub hM2sub)
    rw [card_union_of_disjoint hM12_disj, hY'4] at hu; omega
  have hM2c : (M2 \ L).card = 2 := by
    have h1 := two_sdiff g (mem_union_left _ hM1A)
    have h2 := two_sdiff g (mem_union_left _ hM2A)
    have hu := card_le_card (union_subset hM1sub hM2sub)
    rw [card_union_of_disjoint hM12_disj, hY'4] at hu; omega
  have hY'union : (M1 \ L) ∪ (M2 \ L) = Y' :=
    eq_of_subset_of_card_le (union_subset hM1sub hM2sub)
      (by rw [card_union_of_disjoint hM12_disj, hM1c, hM2c, hY'4])
  -- Elke lijn M ∈ Hp F L \ {L} heeft (M \ L).card = 2!
  have hall_two : ∀ M ∈ Hp F L, M ≠ L → (M \ L).card = 2 := by
    intro M hM hMne
    by_cases hhit : ∃ x ∈ S6 F L, x ∈ M
    · obtain ⟨x, hxS, hxM⟩ := hhit
      obtain ⟨y, hy, rfl⟩ := s6_line_eq_pair g hL h6 hxS hM hxM
      have hsub : ({x, y} : Line) \ L = {x, y} := by
        ext z; simp only [mem_sdiff, mem_insert, mem_singleton, and_iff_left_iff_imp]
        rintro (rfl | rfl)
        · exact (mem_s6.1 hxS).1
        · exact (mem_sdiff.1 (mem_of_mem_erase hy)).2
      rw [hsub, card_pair (ne_of_mem_erase hy).symm]
    · push Not at hhit
      have hge : 2 ≤ (M \ L).card := by
        rcases hp_cases hM with rfl | hA | hO
        · exact absurd rfl hMne
        · exact two_sdiff g (mem_union_left _ hA)
        · exact two_sdiff g (mem_union_right _ hO)
      have hsubY : M \ L ⊆ Y' := fun z hz =>
        mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩, fun hzS => hhit z hzS (mem_sdiff.1 hz).1⟩
      by_contra hne2
      have hge3 : 3 ≤ (M \ L).card := by omega
      have hMF : M ∈ F := (mem_filter.1 hM).1
      have h1 : ((M \ L) ∩ (M1 \ L)).card ≤ 1 := by
        by_cases hEq : M = M1
        · rw [hEq, hM1c] at hge3; omega
        · exact (card_le_card (fun z hz => by
            obtain ⟨h1, h2⟩ := mem_inter.1 hz
            exact mem_inter.2 ⟨(mem_sdiff.1 h1).1, (mem_sdiff.1 h2).1⟩)).trans
              (g.linear M hMF M1 (mem_filter.1 hM1A).1 hEq)
      have h2 : ((M \ L) ∩ (M2 \ L)).card ≤ 1 := by
        by_cases hEq : M = M2
        · rw [hEq, hM2c] at hge3; omega
        · exact (card_le_card (fun z hz => by
            obtain ⟨h1, h2⟩ := mem_inter.1 hz
            exact mem_inter.2 ⟨(mem_sdiff.1 h1).1, (mem_sdiff.1 h2).1⟩)).trans
              (g.linear M hMF M2 (mem_filter.1 hM2A).1 hEq)
      have hcov : M \ L ⊆ ((M \ L) ∩ (M1 \ L)) ∪ ((M \ L) ∩ (M2 \ L)) := fun z hz => by
        have := hY'union.symm ▸ hsubY hz
        rcases mem_union.1 this with h | h
        · exact mem_union_left _ (mem_inter.2 ⟨hz, h⟩)
        · exact mem_union_right _ (mem_inter.2 ⟨hz, h⟩)
      have := (card_le_card hcov).trans (card_union_le _ _)
      omega
  -- Bijectie eX : (univ \ L) ≃ Fin 7 waarbij Y' ↔ {0,1,2,3} en S6 ↔ {4,5,6}:
  let eY : Y' ≃ Fin 4 := Y'.equivFin.trans (finCongr hY'4)
  let eS : S6 F L ≃ Fin 3 := (S6 F L).equivFin.trans (finCongr hs3)
  let idx (x : P) : Fin 7 :=
    if h1 : x ∈ Y' then Fin.castLE (by omega) (eY ⟨x, h1⟩)
    else if h2 : x ∈ S6 F L then ⟨(eS ⟨x, h2⟩).val + 4, by omega⟩
    else 0
  have hidx_Y : ∀ x (hx : x ∈ Y'), (idx x).val < 4 := fun x hx => by
    simp only [idx, dite_eq_left hx]; exact (eY ⟨x, hx⟩).isLt
  have hidx_S : ∀ x (hx : x ∈ S6 F L), 4 ≤ (idx x).val := fun x hx => by
    have hnotY : x ∉ Y' := fun h => (mem_sdiff.1 h).2 hx
    simp only [idx, dite_eq_right hnotY, dite_eq_left hx]; omega
  have hidx_inj : ∀ x ∈ univ \ L, ∀ y ∈ univ \ L, idx x = idx y → x = y := by
    intro x hx y hy hEq
    by_cases hxS : x ∈ S6 F L <;> by_cases hyS : y ∈ S6 F L
    · have hxY : x ∉ Y' := fun h => (mem_sdiff.1 h).2 hxS
      have hyY : y ∉ Y' := fun h => (mem_sdiff.1 h).2 hyS
      simp only [idx, dite_eq_right hxY, dite_eq_left hxS, dite_eq_right hyY, dite_eq_left hyS] at hEq
      have hval : eS ⟨x, hxS⟩ = eS ⟨y, hyS⟩ := by apply Fin.ext; have := Fin.ext_iff.1 hEq; dsimp at this; omega
      exact congrArg Subtype.val (eS.injective hval)
    · have hyY : y ∈ Y' := mem_sdiff.2 ⟨hy, hyS⟩
      have h1 := hidx_S x hxS; have h2 := hidx_Y y hyY; omega
    · have hxY : x ∈ Y' := mem_sdiff.2 ⟨hx, hxS⟩
      have h1 := hidx_Y x hxY; have h2 := hidx_S y hyS; omega
    · have hxY : x ∈ Y' := mem_sdiff.2 ⟨hx, hxS⟩
      have hyY : y ∈ Y' := mem_sdiff.2 ⟨hy, hyS⟩
      simp only [idx, dite_eq_left hxY, dite_eq_left hyY] at hEq
      exact congrArg Subtype.val (eY.injective (Fin.castLE_injective _ hEq))
  have hidx_surj : ∀ k : Fin 7, ∃ x ∈ univ \ L, idx x = k := by
    intro k
    by_cases hk : k.val < 4
    · let p := eY.symm ⟨k.val, hk⟩
      refine ⟨p.val, (mem_sdiff.1 p.property).1, ?_⟩
      simp only [idx, dite_eq_left p.property, Subtype.coe_eta]
      dsimp only [p]; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
    · let p := eS.symm ⟨k.val - 4, by omega⟩
      have hpY : p.val ∉ Y' := fun h => (mem_sdiff.1 h).2 p.property
      refine ⟨p.val, (filter_subset _ _) p.property, ?_⟩
      simp only [idx, dite_eq_right hpY, dite_eq_left p.property, Subtype.coe_eta]
      apply Fin.ext; dsimp only [p]; rw [Equiv.apply_symm_apply]; dsimp; omega
  -- Kleuring c0 op Hp F L: L → 0, elke andere M (met M \ L = {u, v}) → k7S3ColorMat (idx u) (idx v)!
  let c0 : Line → Fin 13 := fun M =>
    if M = L then 0
    else if h2 : (M \ L).card = 2 then
      match (M \ L).toList with
      | [u, v] => k7S3ColorMat (idx u) (idx v)
      | _ => 11
    else 11
  have hc0_pair : ∀ M : Line, M ≠ L → ∀ u v : P, u ≠ v → M \ L = {u, v} →
      c0 M = k7S3ColorMat (idx u) (idx v) := by
    intro M hMne u v huv hEq
    have hc2 : (M \ L).card = 2 := by rw [hEq, card_pair huv]
    simp only [c0, ite_eq_right hMne, dite_eq_left hc2]
    have hlen : (M \ L).toList.length = 2 := by rw [length_toList, hc2]
    match hl : (M \ L).toList with
    | [a, b] =>
      have ha : a ∈ ({u, v} : Finset P) := hEq ▸ mem_toList.1 (by rw [hl]; simp)
      have hb : b ∈ ({u, v} : Finset P) := hEq ▸ mem_toList.1 (by rw [hl]; simp)
      have hnd : ([a, b] : List P).Nodup := hl ▸ nodup_toList _
      have hab : a ≠ b := by simpa using hnd
      rcases mem_insert.1 ha with ha | ha
      · rw [ha] at hab ⊢
        rcases mem_insert.1 hb with hb | hb
        · exact absurd hb.symm hab
        · rw [mem_singleton.1 hb]
      · rw [mem_singleton.1 ha] at hab ⊢
        rcases mem_insert.1 hb with hb | hb
        · rw [hb]; exact k7S3ColorMat_symm _ _
        · exact absurd (mem_singleton.1 hb).symm hab
    | [] => simp [hl] at hlen
    | [_] => simp [hl] at hlen
    | _ :: _ :: _ :: _ => simp [hl] at hlen
  -- Elke paar {u, v} in univ \ L ligt op een unieke lijn M ∈ Hp F L \ {L} met M \ L = {u, v}:
  have hex_line : ∀ u v : P, u ∈ univ \ L → v ∈ univ \ L → u ≠ v →
      ∃ M ∈ Hp F L, M ≠ L ∧ M \ L = {u, v} := by
    intro u v hu hv huv
    obtain ⟨M, hMF, huM, hvM⟩ := g.complete u v huv
    have hMne : M ≠ L := fun h => (mem_sdiff.1 hu).2 (h ▸ huM)
    have hge2 : 2 ≤ (M \ L).card := by
      rw [← card_pair huv]; apply card_le_card
      intro z hz; rcases mem_insert.1 hz with rfl | hz
      · exact mem_sdiff.2 ⟨huM, (mem_sdiff.1 hu).2⟩
      · rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hvM, (mem_sdiff.1 hv).2⟩
    have hMHp : M ∈ Hp F L := mem_filter.2 ⟨hMF, Or.inr hge2⟩
    have hc2 := hall_two M hMHp hMne
    refine ⟨M, hMHp, hMne, (eq_of_subset_of_card_le (fun z hz => by
      rcases mem_insert.1 hz with rfl | hz
      · exact mem_sdiff.2 ⟨huM, (mem_sdiff.1 hu).2⟩
      · rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hvM, (mem_sdiff.1 hv).2⟩)
      (by rw [card_pair huv, hc2])).symm⟩
  -- Hulplemma: elke kleur k7S3ColorMat (idx u) (idx v) zit in cols F L c0 u:
  have hcol_at : ∀ u v : P, u ∈ univ \ L → v ∈ univ \ L → u ≠ v →
      k7S3ColorMat (idx u) (idx v) ∈ cols F L c0 u := by
    intro u v hu hv huv
    obtain ⟨M, hMHp, hMne, hMeq⟩ := hex_line u v hu hv huv
    have huM : u ∈ M := (mem_sdiff.1 (hMeq.symm ▸ mem_insert_self _ _)).1
    exact mem_image.2 ⟨M, mem_thru.2 ⟨hMHp, huM⟩, hc0_pair M hMne u v huv hMeq⟩
  -- Properness van c0 op Hp F L:
  have hproper : ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c0 M ≠ c0 N := by
    intro M hM N hN hne hnd hEq
    by_cases hML : M = L
    · rw [hML] at hne hnd hEq
      have hNne : N ≠ L := hne.symm
      obtain ⟨p, hpL, hpN⟩ := not_disjoint_iff.1 hnd
      have hNA : N ∈ Anc F L := by
        rcases hp_cases hN with rfl | hA | hO
        · exact absurd rfl hNne
        · exact hA
        · exact absurd hpL (disjoint_left.1 (mem_filter.1 hO).2 hpN)
      obtain ⟨u, v, huv, hNeq⟩ := card_eq_two.1 (hall_two N hN hNne)
      have huY : u ∈ Y' := mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 (hNeq.symm ▸ mem_insert_self _ _)).2⟩,
        fun h => s6_not_mem_anc g h6 h hNA (mem_sdiff.1 (hNeq.symm ▸ mem_insert_self _ _)).1⟩
      have hvY : v ∈ Y' := mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 (hNeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2⟩,
        fun h => s6_not_mem_anc g h6 h hNA (mem_sdiff.1 (hNeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
      rw [show c0 L = 0 from by simp [c0], hc0_pair N hNne u v huv hNeq] at hEq
      have hiuv : idx u ≠ idx v := fun h => huv (hidx_inj u (mem_sdiff.1 huY).1 v (mem_sdiff.1 hvY).1 h)
      exact k7S3ColorMat_k4_ne_zero (idx u) (idx v) (hidx_Y u huY) (hidx_Y v hvY) hiuv hEq.symm
    by_cases hNL : N = L
    · rw [hNL] at hne hnd hEq
      obtain ⟨p, hpM, hpL⟩ := not_disjoint_iff.1 hnd
      have hMA : M ∈ Anc F L := by
        rcases hp_cases hM with rfl | hA | hO
        · exact absurd rfl hML
        · exact hA
        · exact absurd hpL (disjoint_left.1 (mem_filter.1 hO).2 hpM)
      obtain ⟨u, v, huv, hMeq⟩ := card_eq_two.1 (hall_two M hM hML)
      have huY : u ∈ Y' := mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 (hMeq.symm ▸ mem_insert_self _ _)).2⟩,
        fun h => s6_not_mem_anc g h6 h hMA (mem_sdiff.1 (hMeq.symm ▸ mem_insert_self _ _)).1⟩
      have hvY : v ∈ Y' := mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 (hMeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2⟩,
        fun h => s6_not_mem_anc g h6 h hMA (mem_sdiff.1 (hMeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
      rw [show c0 L = 0 from by simp [c0], hc0_pair M hML u v huv hMeq] at hEq
      have hiuv : idx u ≠ idx v := fun h => huv (hidx_inj u (mem_sdiff.1 huY).1 v (mem_sdiff.1 hvY).1 h)
      exact k7S3ColorMat_k4_ne_zero (idx u) (idx v) (hidx_Y u huY) (hidx_Y v hvY) hiuv hEq
    · obtain ⟨u1, v1, huv1, hMeq⟩ := card_eq_two.1 (hall_two M hM hML)
      obtain ⟨u2, v2, huv2, hNeq⟩ := card_eq_two.1 (hall_two N hN hNL)
      have hu1X : u1 ∈ univ \ L := mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 (hMeq.symm ▸ mem_insert_self _ _)).2⟩
      have hv1X : v1 ∈ univ \ L := mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 (hMeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2⟩
      have hu2X : u2 ∈ univ \ L := mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 (hNeq.symm ▸ mem_insert_self _ _)).2⟩
      have hv2X : v2 ∈ univ \ L := mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 (hNeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2⟩
      rw [hc0_pair M hML u1 v1 huv1 hMeq, hc0_pair N hNL u2 v2 huv2 hNeq] at hEq
      obtain ⟨p, hpM, hpN⟩ := not_disjoint_iff.1 hnd
      by_cases hpL : p ∈ L
      · -- Beide in Anc F L, dus in Y' = {0,1,2,3} → k7S3ColorMat is injectief op K₄!
        have hMA : M ∈ Anc F L := by
          rcases hp_cases hM with rfl | hA | hO
          · exact absurd rfl hML
          · exact hA
          · exact absurd hpL (disjoint_left.1 (mem_filter.1 hO).2 hpM)
        have hNA : N ∈ Anc F L := by
          rcases hp_cases hN with rfl | hA | hO
          · exact absurd rfl hNL
          · exact hA
          · exact absurd hpL (disjoint_left.1 (mem_filter.1 hO).2 hpN)
        have hu1Y : u1 ∈ Y' := mem_sdiff.2 ⟨hu1X, fun h => s6_not_mem_anc g h6 h hMA (mem_sdiff.1 (hMeq.symm ▸ mem_insert_self _ _)).1⟩
        have hv1Y : v1 ∈ Y' := mem_sdiff.2 ⟨hv1X, fun h => s6_not_mem_anc g h6 h hMA (mem_sdiff.1 (hMeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
        have hu2Y : u2 ∈ Y' := mem_sdiff.2 ⟨hu2X, fun h => s6_not_mem_anc g h6 h hNA (mem_sdiff.1 (hNeq.symm ▸ mem_insert_self _ _)).1⟩
        have hv2Y : v2 ∈ Y' := mem_sdiff.2 ⟨hv2X, fun h => s6_not_mem_anc g h6 h hNA (mem_sdiff.1 (hNeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
        have h1ne : idx u1 ≠ idx v1 := fun h => huv1 (hidx_inj u1 hu1X v1 hv1X h)
        have h2ne : idx u2 ≠ idx v2 := fun h => huv2 (hidx_inj u2 hu2X v2 hv2X h)
        rcases k7S3ColorMat_k4_inj _ _ _ _ (hidx_Y u1 hu1Y) (hidx_Y v1 hv1Y) (hidx_Y u2 hu2Y) (hidx_Y v2 hv2Y) h1ne h2ne hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have huEq := hidx_inj u1 hu1X u2 hu2X h1
          have hvEq := hidx_inj v1 hv1X v2 hv2X h2
          exact hne (g.eq (mem_filter.1 hM).1 (mem_filter.1 hN).1 huv1
            (mem_sdiff.1 (hMeq.symm ▸ mem_insert_self _ _)).1
            (mem_sdiff.1 (hMeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
            (huEq ▸ (mem_sdiff.1 (hNeq.symm ▸ mem_insert_self _ _)).1)
            (hvEq ▸ (mem_sdiff.1 (hNeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1))
        · have huEq := hidx_inj u1 hu1X v2 hv2X h1
          have hvEq := hidx_inj v1 hv1X u2 hu2X h2
          exact hne (g.eq (mem_filter.1 hM).1 (mem_filter.1 hN).1 huv1
            (mem_sdiff.1 (hMeq.symm ▸ mem_insert_self _ _)).1
            (mem_sdiff.1 (hMeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
            (huEq ▸ (mem_sdiff.1 (hNeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1)
            (hvEq ▸ (mem_sdiff.1 (hNeq.symm ▸ mem_insert_self _ _)).1))
      · -- Buitensnijpunt p ∈ (M \ L) ∩ (N \ L):
        have hpM' : p ∈ ({u1, v1} : Finset P) := hMeq ▸ mem_sdiff.2 ⟨hpM, hpL⟩
        have hpN' : p ∈ ({u2, v2} : Finset P) := hNeq ▸ mem_sdiff.2 ⟨hpN, hpL⟩
        have hpair_ne : ({u1, v1} : Finset P) ≠ {u2, v2} := fun h => hne (g.eq (mem_filter.1 hM).1 (mem_filter.1 hN).1 huv1
          (mem_sdiff.1 (hMeq.symm ▸ mem_insert_self _ _)).1
          (mem_sdiff.1 (hMeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
          (mem_sdiff.1 (hNeq.symm ▸ h ▸ mem_insert_self _ _)).1
          (mem_sdiff.1 (hNeq.symm ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))).1)
        have hpX : p ∈ univ \ L := mem_sdiff.2 ⟨mem_univ _, hpL⟩
        rcases mem_insert.1 hpM' with hM1 | hM1 <;> rcases mem_insert.1 hpN' with hN1 | hN1
        · rw [← hM1] at hEq hpair_ne huv1; rw [← hN1] at hEq hpair_ne huv2
          have hv12 : v1 ≠ v2 := fun h => hpair_ne (by rw [h])
          exact k7S3ColorMat_proper (idx p) (idx v1) (idx v2)
            (fun h => huv1 (hidx_inj p hpX v1 hv1X h))
            (fun h => huv2 (hidx_inj p hpX v2 hv2X h))
            (fun h => hv12 (hidx_inj v1 hv1X v2 hv2X h)) hEq
        · have hN1' := mem_singleton.1 hN1
          rw [← hM1] at hEq hpair_ne huv1; rw [← hN1'] at hEq hpair_ne huv2
          have hv1u2 : v1 ≠ u2 := fun h => hpair_ne (by rw [h, pair_comm])
          rw [k7S3ColorMat_symm (idx u2) (idx p)] at hEq
          exact k7S3ColorMat_proper (idx p) (idx v1) (idx u2)
            (fun h => huv1 (hidx_inj p hpX v1 hv1X h))
            (fun h => huv2.symm (hidx_inj p hpX u2 hu2X h))
            (fun h => hv1u2 (hidx_inj v1 hv1X u2 hu2X h)) hEq
        · have hM1' := mem_singleton.1 hM1
          rw [← hM1'] at hEq hpair_ne huv1; rw [← hN1] at hEq hpair_ne huv2
          have hu1v2 : u1 ≠ v2 := fun h => hpair_ne (by rw [h, pair_comm])
          rw [k7S3ColorMat_symm (idx u1) (idx p)] at hEq
          exact k7S3ColorMat_proper (idx p) (idx u1) (idx v2)
            (fun h => huv1.symm (hidx_inj p hpX u1 hu1X h))
            (fun h => huv2 (hidx_inj p hpX v2 hv2X h))
            (fun h => hu1v2 (hidx_inj u1 hu1X v2 hv2X h)) hEq
        · have hM1' := mem_singleton.1 hM1
          have hN1' := mem_singleton.1 hN1
          rw [← hM1'] at hEq hpair_ne huv1; rw [← hN1'] at hEq hpair_ne huv2
          have hu12 : u1 ≠ u2 := fun h => hpair_ne (by rw [h])
          rw [k7S3ColorMat_symm (idx u1) (idx p), k7S3ColorMat_symm (idx u2) (idx p)] at hEq
          exact k7S3ColorMat_proper (idx p) (idx u1) (idx u2)
            (fun h => huv1.symm (hidx_inj p hpX u1 hu1X h))
            (fun h => huv2.symm (hidx_inj p hpX u2 hu2X h))
            (fun h => hu12 (hidx_inj u1 hu1X u2 hu2X h)) hEq
  -- Goede pm-verzameling: alle 5 punten met idx x ∉ {3, 4} (want u ≤ 5 door aStar!):
  let Gpm : Finset P := (univ \ L).filter (fun x => idx x ≠ 3 ∧ idx x ≠ 4)
  have hu_le5 : u F L ≤ 5 := by
    have hpos : 1 ≤ (L.filter (fun a => 0 < r F L a)).card :=
      card_pos.2 ⟨aStar, mem_filter.2 ⟨haStarL, by omega⟩⟩
    unfold u; omega
  have hGpm_card : u F L ≤ Gpm.card := by
    have hsub : (univ \ L) \ Gpm ⊆ (univ \ L).filter (fun x => idx x = 3 ∨ idx x = 4) := by
      intro x hx; obtain ⟨hxX, hxG⟩ := mem_sdiff.1 hx
      refine mem_filter.2 ⟨hxX, ?_⟩
      by_contra h; push Not at h; exact hxG (mem_filter.2 ⟨hxX, h⟩)
    have hle2 : ((univ \ L).filter (fun x => idx x = 3 ∨ idx x = 4)).card ≤ 2 := by
      have himg : ((univ \ L).filter (fun x => idx x = 3 ∨ idx x = 4)).image idx ⊆ {3, 4} := by
        intro k hk; obtain ⟨x, hx, rfl⟩ := mem_image.1 hk
        rcases (mem_filter.1 hx).2 with h | h <;> rw [h] <;> simp
      have hinj : Set.InjOn idx ((univ \ L).filter (fun x => idx x = 3 ∨ idx x = 4) : Set P) :=
        fun x hx y hy h => hidx_inj x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 h
      rw [← card_image_of_injOn hinj]
      exact (card_le_card himg).trans (by decide)
    have hdiff := card_sdiff_of_subset (show Gpm ⊆ univ \ L from filter_subset _ _)
    rw [card_outside_seven h6] at hdiff
    have := (card_le_card hsub).trans hle2
    omega
  obtain ⟨pm, hpmX, hpminj, hG1, hG2⟩ := exists_pm_of_good_set h6 c0 1 Gpm (filter_subset _ _) hGpm_card
    (fun x hx hγ => by
      obtain ⟨hxX, hne3, hne4⟩ := mem_filter.1 hx
      obtain ⟨M, hMthru, hMcol⟩ := mem_image.1 hγ
      obtain ⟨hMHp, hxM⟩ := mem_thru.1 hMthru
      have hMne : M ≠ L := fun h => (mem_sdiff.1 hxX).2 (h ▸ hxM)
      obtain ⟨u, v, huv, hMeq⟩ := card_eq_two.1 (hall_two M hMHp hMne)
      rw [hc0_pair M hMne u v huv hMeq] at hMcol
      have huX : u ∈ univ \ L := mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 (hMeq.symm ▸ mem_insert_self _ _)).2⟩
      have hvX : v ∈ univ \ L := mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 (hMeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2⟩
      have hiuv : idx u ≠ idx v := fun h => huv (hidx_inj u huX v hvX h)
      have hxuv : x = u ∨ x = v := by
        have : x ∈ ({u, v} : Finset P) := hMeq ▸ mem_sdiff.2 ⟨hxM, (mem_sdiff.1 hxX).2⟩
        rcases mem_insert.1 this with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (mem_singleton.1 h)
      rcases k7S3ColorMat_no_gamma_good _ _ hiuv hMcol with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hxuv with rfl | rfl
      · exact hne3 h1
      · exact hne4 h2
      · exact hne4 h1
      · exact hne3 h2)
    (fun x hx _ => by
      obtain ⟨hxX, hne3, hne4⟩ := mem_filter.1 hx
      obtain ⟨k, hkne, hk0⟩ := k7S3ColorMat_good_zero (idx x) hne3 hne4
      obtain ⟨y, hyX, rfl⟩ := hidx_surj k
      have hxy : x ≠ y := fun h => hkne (by rw [h])
      exact hk0 ▸ hcol_at x y hxX hyX hxy)
  refine colorable_of_assemble6 g hL h6 c0 (by simp [c0]) hproper 1 (by decide) pm hpmX hpminj hG1 hG2 ?_ ?_
  · intro _ x hxL _
    have hxX : x ∈ univ \ L := mem_sdiff.2 ⟨mem_univ _, hxL⟩
    obtain ⟨k, hkne, hk01⟩ := k7S3ColorMat_cov_01 (idx x)
    obtain ⟨y, hyX, rfl⟩ := hidx_surj k
    have hxy : x ≠ y := fun h => hkne (by rw [h])
    rcases hk01 with h0 | h1
    · left; exact h0 ▸ hcol_at x y hxX hyX hxy
    · right; exact h1 ▸ hcol_at x y hxX hyX hxy
  · intro a haL hra1 x hxL haxF
    have hxX : x ∈ univ \ L := mem_sdiff.2 ⟨mem_univ _, hxL⟩
    have h0a : (0 : Fin 13) ∈ cols F L c0 a :=
      mem_image.2 ⟨L, mem_thru.2 ⟨mem_filter.2 ⟨hL, Or.inl rfl⟩, haL⟩, by simp [c0]⟩
    by_cases hxS : x ∈ S6 F L
    · have ho6 : o F L x = 6 := (mem_s6.1 hxS).2
      have h0x : (0 : Fin 13) ∈ cols F L c0 x := by
        obtain ⟨k, hkne, hk0⟩ := k7S3ColorMat_s6_hits_zero (idx x) (hidx_S x hxS)
        obtain ⟨y, hyX, rfl⟩ := hidx_surj k
        have hxy : x ≠ y := fun h => hkne (by rw [h])
        rw [k7S3ColorMat_symm] at hk0
        exact hk0 ▸ hcol_at x y hxX hyX hxy
      have h0in : (0 : Fin 13) ∈ cols F L c0 a ∩ cols F L c0 x := mem_inter.2 ⟨h0a, h0x⟩
      by_cases hra2 : r F L a = 2
      · obtain ⟨N1, N2, hN12, hTa'⟩ := card_eq_two.1 hra2
        have hN1A : N1 ∈ Anc F L := (mem_thru.1 (hTa' ▸ mem_insert_self _ _)).1
        have hN2A : N2 ∈ Anc F L := (mem_thru.1 (hTa' ▸ mem_insert_of_mem (mem_singleton_self _))).1
        have hN1a : a ∈ N1 := (mem_thru.1 (hTa' ▸ mem_insert_self _ _)).2
        have hN2a : a ∈ N2 := (mem_thru.1 (hTa' ▸ mem_insert_of_mem (mem_singleton_self _))).2
        have hN1Hp : N1 ∈ Hp F L := mem_filter.2 ⟨(mem_filter.1 hN1A).1, Or.inr (two_sdiff g (mem_union_left _ hN1A))⟩
        have hN2Hp : N2 ∈ Hp F L := mem_filter.2 ⟨(mem_filter.1 hN2A).1, Or.inr (two_sdiff g (mem_union_left _ hN2A))⟩
        have hN1ne : N1 ≠ L := fun h => by have := two_sdiff g (mem_union_left _ hN1A); rw [h, sdiff_self] at this; simp at this
        have hN2ne : N2 ≠ L := fun h => by have := two_sdiff g (mem_union_left _ hN2A); rw [h, sdiff_self] at this; simp at this
        obtain ⟨u1, v1, huv1, hN1eq⟩ := card_eq_two.1 (hall_two N1 hN1Hp hN1ne)
        obtain ⟨u2, v2, huv2, hN2eq⟩ := card_eq_two.1 (hall_two N2 hN2Hp hN2ne)
        have hdisjN : Disjoint (N1 \ L) (N2 \ L) := by
          rw [disjoint_left]; intro z hz1 hz2
          have hza : z ≠ a := fun h => (mem_sdiff.1 hz1).2 (h ▸ haL)
          exact hN12 (g.eq (mem_filter.1 hN1A).1 (mem_filter.1 hN2A).1 hza
            (mem_sdiff.1 hz1).1 hN1a (mem_sdiff.1 hz2).1 hN2a)
        have hY_mem : ∀ N, N ∈ Anc F L → ∀ z ∈ N \ L, z ∈ Y' := fun N hNA z hz =>
          mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩, fun h => s6_not_mem_anc g h6 h hNA (mem_sdiff.1 hz).1⟩
        have hu1Y := hY_mem N1 hN1A u1 (hN1eq.symm ▸ mem_insert_self _ _)
        have hv1Y := hY_mem N1 hN1A v1 (hN1eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
        have hu2Y := hY_mem N2 hN2A u2 (hN2eq.symm ▸ mem_insert_self _ _)
        have hv2Y := hY_mem N2 hN2A v2 (hN2eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
        have hu1X := (mem_sdiff.1 hu1Y).1; have hv1X := (mem_sdiff.1 hv1Y).1
        have hu2X := (mem_sdiff.1 hu2Y).1; have hv2X := (mem_sdiff.1 hv2Y).1
        have hne_i : ∀ p q, p ∈ univ \ L → q ∈ univ \ L → p ≠ q → idx p ≠ idx q :=
          fun p q hp hq hpq h => hpq (hidx_inj p hp q hq h)
        have h12a : u1 ≠ u2 := fun h => disjoint_left.1 hdisjN (hN1eq.symm ▸ mem_insert_self _ _) (hN2eq.symm ▸ h ▸ mem_insert_self _ _)
        have h12b : u1 ≠ v2 := fun h => disjoint_left.1 hdisjN (hN1eq.symm ▸ mem_insert_self _ _) (hN2eq.symm ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))
        have h12c : v1 ≠ u2 := fun h => disjoint_left.1 hdisjN (hN1eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)) (hN2eq.symm ▸ h ▸ mem_insert_self _ _)
        have h12d : v1 ≠ v2 := fun h => disjoint_left.1 hdisjN (hN1eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)) (hN2eq.symm ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))
        obtain ⟨k, hkne, hkmatch⟩ := k7S3ColorMat_s6_hits_matching
          (idx u1) (idx v1) (idx u2) (idx v2) (idx x)
          (hidx_Y u1 hu1Y) (hidx_Y v1 hv1Y) (hidx_Y u2 hu2Y) (hidx_Y v2 hv2Y)
          (hne_i _ _ hu1X hv1X huv1) (hne_i _ _ hu1X hu2X h12a) (hne_i _ _ hu1X hv2X h12b)
          (hne_i _ _ hv1X hu2X h12c) (hne_i _ _ hv1X hv2X h12d) (hne_i _ _ hu2X hv2X huv2)
          (hidx_S x hxS)
        obtain ⟨w, hwX, rfl⟩ := hidx_surj k
        have hwx : x ≠ w := fun h => hkne (by rw [h])
        have hwx_col : k7S3ColorMat (idx w) (idx x) ∈ cols F L c0 x := by
          rw [k7S3ColorMat_symm]; exact hcol_at x w hxX hwX hwx
        have hne0 : k7S3ColorMat (idx w) (idx x) ≠ 0 := by
          rcases hkmatch with h | h <;> rw [h]
          · exact k7S3ColorMat_k4_ne_zero _ _ (hidx_Y u1 hu1Y) (hidx_Y v1 hv1Y) (hne_i _ _ hu1X hv1X huv1)
          · exact k7S3ColorMat_k4_ne_zero _ _ (hidx_Y u2 hu2Y) (hidx_Y v2 hv2Y) (hne_i _ _ hu2X hv2X huv2)
        have ha_col : k7S3ColorMat (idx w) (idx x) ∈ cols F L c0 a := by
          rcases hkmatch with h | h
          · rw [h, ← hc0_pair N1 hN1ne u1 v1 huv1 hN1eq]
            exact mem_image.2 ⟨N1, mem_thru.2 ⟨hN1Hp, hN1a⟩, rfl⟩
          · rw [h, ← hc0_pair N2 hN2ne u2 v2 huv2 hN2eq]
            exact mem_image.2 ⟨N2, mem_thru.2 ⟨hN2Hp, hN2a⟩, rfl⟩
        have hge2 : 2 ≤ (cols F L c0 a ∩ cols F L c0 x).card := by
          rw [← card_pair hne0.symm]; apply card_le_card
          intro z hz; rcases mem_insert.1 hz with rfl | hz
          · exact h0in
          · rw [mem_singleton.1 hz]; exact mem_inter.2 ⟨ha_col, hwx_col⟩
        omega
      · have hr1 : r F L a = 1 := by have := hr_le2 a haL; omega
        have hge1 : 1 ≤ (cols F L c0 a ∩ cols F L c0 x).card := card_pos.2 ⟨0, h0in⟩
        omega
    · -- x ∈ Y': als r(a) = 2 dan dekt a heel Y' (4 punten), tegenspraak met {a, x} ∈ F!
      have ho_le5 : o F L x ≤ 5 := by
        have hb := outside_budget g hxL; rw [card_outside_seven h6] at hb
        have hne6 : o F L x ≠ 6 := fun h => hxS (mem_s6.2 ⟨hxL, h⟩)
        omega
      have hr_le1 : r F L a ≤ 1 := by
        by_contra hgt; have hra2 : r F L a = 2 := by have := hr_le2 a haL; omega
        obtain ⟨N1, N2, hN12, hTa'⟩ := card_eq_two.1 hra2
        have hN1A : N1 ∈ Anc F L := (mem_thru.1 (hTa' ▸ mem_insert_self _ _)).1
        have hN2A : N2 ∈ Anc F L := (mem_thru.1 (hTa' ▸ mem_insert_of_mem (mem_singleton_self _))).1
        have hN1a : a ∈ N1 := (mem_thru.1 (hTa' ▸ mem_insert_self _ _)).2
        have hN2a : a ∈ N2 := (mem_thru.1 (hTa' ▸ mem_insert_of_mem (mem_singleton_self _))).2
        have hN1sub : N1 \ L ⊆ Y' := fun z hz =>
          mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩, fun h => s6_not_mem_anc g h6 h hN1A (mem_sdiff.1 hz).1⟩
        have hN2sub : N2 \ L ⊆ Y' := fun z hz =>
          mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩, fun h => s6_not_mem_anc g h6 h hN2A (mem_sdiff.1 hz).1⟩
        have hdisj : Disjoint (N1 \ L) (N2 \ L) := by
          rw [disjoint_left]; intro z hz1 hz2
          have hza : z ≠ a := fun h => (mem_sdiff.1 hz1).2 (h ▸ haL)
          exact hN12 (g.eq (mem_filter.1 hN1A).1 (mem_filter.1 hN2A).1 hza
            (mem_sdiff.1 hz1).1 hN1a (mem_sdiff.1 hz2).1 hN2a)
        have hEqY : (N1 \ L) ∪ (N2 \ L) = Y' :=
          eq_of_subset_of_card_le (union_subset hN1sub hN2sub) (by
            rw [card_union_of_disjoint hdisj, hY'4]
            have := two_sdiff g (mem_union_left _ hN1A)
            have := two_sdiff g (mem_union_left _ hN2A); omega)
        have hxY : x ∈ Y' := mem_sdiff.2 ⟨hxX, hxS⟩
        rcases mem_union.1 (hEqY.symm ▸ hxY) with hx1 | hx2
        · exact not_pair g hN1A haL hxL hN1a (mem_sdiff.1 hx1).1 haxF
        · exact not_pair g hN2A haL hxL hN2a (mem_sdiff.1 hx2).1 haxF
      omega

/-! ## 4. Geval `|S₆| = 2` met `K > 0` -/

/-- Gulzige uitbreiding van een partiële kleuring op de ongebruikte sterranden `{y, s₀}, {y, s₁}`
in kleuren `{2..12}` (`11` kleuren voor maximaal `9` conflicterende gekleurde buren). -/
private theorem greedy_extend_s6_stars {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {s0 s1 : P} (hs0 : s0 ∈ S6 F L) (hs1 : s1 ∈ S6 F L)
    {y5 y6 : P} (hy5 : y5 ∈ (univ \ L) \ {s0, s1}) (hy6 : y6 ∈ (univ \ L) \ {s0, s1})
    (S_init : Finset Line) (hS_sub : S_init ⊆ Hp F L)
    (h0_5 : ({y5, s0} : Line) ∈ S_init) (h0_6 : ({y6, s1} : Line) ∈ S_init)
    (hrem_stars : ∀ M ∈ Hp F L \ S_init,
      ∃ y ∈ (univ \ L) \ {s0, s1}, (M = {y, s0} ∧ y ≠ y5) ∨ (M = {y, s1} ∧ y ≠ y6))
    (c_init : Line → Fin 13)
    (hc0_5 : c_init {y5, s0} = 0) (hc0_6 : c_init {y6, s1} = 0)
    (hprop : ∀ M ∈ S_init, ∀ N ∈ S_init, M ≠ N → ¬ Disjoint M N → c_init M ≠ c_init N) :
    ∃ c : Line → Fin 13,
      (∀ M ∈ S_init, c M = c_init M) ∧
      (∀ M ∈ Hp F L \ S_init, 2 ≤ (c M).val) ∧
      (∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c M ≠ c N) := by
  classical
  -- Inductie op het aantal ontbrekende lijnen (Hp F L \ S_init).card:
  suffices h : ∀ n : ℕ, ∀ S : Finset Line, S ⊆ Hp F L → S_init ⊆ S →
      (Hp F L \ S).card = n →
      ∀ c : Line → Fin 13,
        (∀ M ∈ S_init, c M = c_init M) →
        (∀ M ∈ S \ S_init, 2 ≤ (c M).val) →
        (∀ M ∈ S, ∀ N ∈ S, M ≠ N → ¬ Disjoint M N → c M ≠ c N) →
        ∃ c' : Line → Fin 13,
          (∀ M ∈ S_init, c' M = c_init M) ∧
          (∀ M ∈ Hp F L \ S_init, 2 ≤ (c' M).val) ∧
          (∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c' M ≠ c' N) by
    exact h (Hp F L \ S_init).card S_init hS_sub (Subset.refl _) rfl c_init
      (fun _ _ => rfl) (by simp) hprop
  intro n
  induction n with
  | zero =>
    intro S hS _ hzero c hkeep hge2 hpr
    have hEq : S = Hp F L := eq_of_subset_of_card_le hS (by
      have := card_sdiff_of_subset hS; omega)
    subst hEq
    exact ⟨c, hkeep, hge2, hpr⟩
  | succ k ih =>
    intro S hS hSinS hcard c hkeep hge2 hpr
    obtain ⟨M, hMrem⟩ := card_pos.1 (by omega : 0 < (Hp F L \ S).card)
    have hMHp : M ∈ Hp F L := (mem_sdiff.1 hMrem).1
    have hMnotS : M ∉ S := (mem_sdiff.1 hMrem).2
    have hMnotInit : M ∉ S_init := fun h => hMnotS (hSinS h)
    obtain ⟨y, hyY', hor⟩ := hrem_stars M (mem_sdiff.2 ⟨hMHp, hMnotInit⟩)
    -- Tel alle buren N ∈ S van M die kleur ≥ 2 hebben (hoogstens 9!):
    let pal : Finset (Fin 13) := univ.filter (fun z : Fin 13 => 2 ≤ z.val)
    have hpal11 : pal.card = 11 := by decide
    let used : Finset (Fin 13) := (S.filter (fun N => ¬ Disjoint M N)).image c
    -- Helper: voor elk punt y ∈ Y' heeft Hp F L hoogstens 6 lijnen door y (want M \ L ⊆ X \ {y}):
    have hdeg_y : (thru (Hp F L) y).card ≤ 6 := by
      have hyL : y ∉ L := (mem_sdiff.1 (mem_sdiff.1 hyY').1).2
      have hsub : thru (Hp F L) y ⊆ thru (Anc F L) y ∪ thru (Out F L) y := by
        intro N hN; obtain ⟨hNHp, hyN⟩ := mem_thru.1 hN
        rcases hp_cases hNHp with rfl | hA | hO
        · exact absurd hyN hyL
        · exact mem_union_left _ (mem_thru.2 ⟨hA, hyN⟩)
        · exact mem_union_right _ (mem_thru.2 ⟨hO, hyN⟩)
      have hb := outside_budget g hyL
      rw [card_outside_seven h6] at hb
      have := (card_le_card hsub).trans (card_union_le _ _)
      unfold o at hb; omega
    have hdeg_s : ∀ s ∈ S6 F L, (thru (Hp F L) s).card ≤ 6 := by
      intro s hs
      have hsL : s ∉ L := (mem_s6.1 hs).1
      have hsub : thru (Hp F L) s ⊆ thru (Anc F L) s ∪ thru (Out F L) s := by
        intro N hN; obtain ⟨hNHp, hsN⟩ := mem_thru.1 hN
        rcases hp_cases hNHp with rfl | hA | hO
        · exact absurd hsN hsL
        · exact mem_union_left _ (mem_thru.2 ⟨hA, hsN⟩)
        · exact mem_union_right _ (mem_thru.2 ⟨hO, hsN⟩)
      have hb := outside_budget g hsL
      rw [card_outside_seven h6] at hb
      have := (card_le_card hsub).trans (card_union_le _ _)
      unfold o at hb; omega
    have hused_inter_le : (used ∩ pal).card ≤ 9 := by
      have hsub_s : ∀ s ∈ S6 F L, ∀ ys : P, M = {y, s} → ys ≠ y → ({ys, s} : Line) ∈ S_init →
          c_init {ys, s} = 0 → (used ∩ pal).card ≤ 9 := by
        intro s hs ys hMeq hysy hysIn hcys0
        -- M ∈ thru (Hp F L) y en M ∈ thru (Hp F L) s, terwijl M ∉ S en {ys, s} kleur 0 ∉ pal heeft!
        let Ay := (thru (Hp F L) y).erase M
        let As := ((thru (Hp F L) s).erase M).erase {ys, s}
        have hM_y : M ∈ thru (Hp F L) y := mem_thru.2 ⟨hMHp, hMeq ▸ mem_insert_self _ _⟩
        have hM_s : M ∈ thru (Hp F L) s := mem_thru.2 ⟨hMHp, hMeq ▸ mem_insert_of_mem (mem_singleton_self _)⟩
        have hys_ne_M : ({ys, s} : Line) ≠ M := fun h => hMnotS (h ▸ hSinS hysIn)
        have hys_in_s : ({ys, s} : Line) ∈ (thru (Hp F L) s).erase M :=
          mem_erase.2 ⟨hys_ne_M, mem_thru.2 ⟨hS_sub hysIn, mem_insert_of_mem (mem_singleton_self _)⟩⟩
        have hAy5 : Ay.card ≤ 5 := by rw [card_erase_of_mem hM_y]; have := hdeg_y; omega
        have hAs4 : As.card ≤ 4 := by
          rw [card_erase_of_mem hys_in_s, card_erase_of_mem hM_s]; have := hdeg_s s hs; omega
        have hsub : used ∩ pal ⊆ (Ay ∪ As).image c := by
          intro col hcol
          obtain ⟨hcu, hcp⟩ := mem_inter.1 hcol
          obtain ⟨N, hN, rfl⟩ := mem_image.1 hcu
          obtain ⟨hNS, hnd⟩ := mem_filter.1 hN
          have hNM : N ≠ M := fun h => hMnotS (h ▸ hNS)
          obtain ⟨p, hpM, hpN⟩ := not_disjoint_iff.1 hnd
          rw [hMeq] at hpM
          rcases mem_insert.1 hpM with rfl | hpM
          · exact mem_image.2 ⟨N, mem_union_left _ (mem_erase.2 ⟨hNM, mem_thru.2 ⟨hS hNS, hpN⟩⟩), rfl⟩
          · rw [mem_singleton.1 hpM] at hpN
            have hN_ne_ys : N ≠ {ys, s} := fun h => by
              have h0 : c N = 0 := by rw [h, hkeep _ hysIn, hcys0]
              have h2 := (mem_filter.1 hcp).2; rw [h0] at h2; simp at h2
            exact mem_image.2 ⟨N, mem_union_right _
              (mem_erase.2 ⟨hN_ne_ys, mem_erase.2 ⟨hNM, mem_thru.2 ⟨hS hNS, hpN⟩⟩⟩), rfl⟩
        calc (used ∩ pal).card ≤ ((Ay ∪ As).image c).card := card_le_card hsub
          _ ≤ (Ay ∪ As).card := card_image_le
          _ ≤ Ay.card + As.card := card_union_le _ _
          _ ≤ 9 := by omega
      rcases hor with ⟨hMeq, hyne⟩ | ⟨hMeq, hyne⟩
      · exact hsub_s s0 hs0 y5 hMeq hyne.symm h0_5 hc0_5
      · exact hsub_s s1 hs1 y6 hMeq hyne.symm h0_6 hc0_6
    have hfree : (pal \ used).Nonempty := by
      apply card_pos.1
      have := card_sdiff_add_card_inter pal used
      rw [inter_comm] at this
      omega
    obtain ⟨colM, hcolM⟩ := hfree
    have hcolM_pal : colM ∈ pal := (mem_sdiff.1 hcolM).1
    have hcolM_not : colM ∉ used := (mem_sdiff.1 hcolM).2
    let c1 : Line → Fin 13 := fun N => if N = M then colM else c N
    refine ih (insert M S) (insert_subset hMHp hS) (hSinS.trans (subset_insert M S)) ?_ c1 ?_ ?_ ?_
    · have hsubEq : Hp F L \ insert M S = (Hp F L \ S).erase M := by
        ext X; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
      rw [hsubEq, card_erase_of_mem hMrem, hcard]; simp
    · intro N hN
      have hNM : N ≠ M := fun h => hMnotInit (h ▸ hN)
      simp only [c1, ite_eq_right hNM]; exact hkeep N hN
    · intro N hN
      obtain ⟨hNS', hNnotI⟩ := mem_sdiff.1 hN
      rcases mem_insert.1 hNS' with rfl | hNS
      · simp only [c1, ite_true]; exact (mem_filter.1 hcolM_pal).2
      · have hNM : N ≠ M := fun h => hMnotS (h ▸ hNS)
        simp only [c1, ite_eq_right hNM]; exact hge2 N (mem_sdiff.2 ⟨hNS, hNnotI⟩)
    · intro A hA B hB hne hnd
      rcases mem_insert.1 hA with hAM' | hAS <;> rcases mem_insert.1 hB with hBM' | hBS
      · exact absurd (hAM'.trans hBM'.symm) hne
      · have hBM : B ≠ M := fun h => hMnotS (h ▸ hBS)
        rw [hAM']; simp only [c1, ite_true, ite_eq_right hBM]
        intro hEq; exact hcolM_not (mem_image.2 ⟨B, mem_filter.2 ⟨hBS, hAM' ▸ hnd⟩, hEq.symm⟩)
      · have hAM : A ≠ M := fun h => hMnotS (h ▸ hAS)
        rw [hBM']; simp only [c1, ite_eq_right hAM, ite_true]
        intro hEq; exact hcolM_not (mem_image.2 ⟨A, mem_filter.2 ⟨hAS, fun hd => hnd (hBM'.symm ▸ hd.symm)⟩, hEq⟩)
      · have hAM : A ≠ M := fun h => hMnotS (h ▸ hAS)
        have hBM : B ≠ M := fun h => hMnotS (h ▸ hBS)
        simp only [c1, ite_eq_right hAM, ite_eq_right hBM]
        exact hpr A hAS B hBS hne hnd

/-- Bij `|S6 F L| = 2` heeft `Pi_Y' := Pi F L ∩ Y'` hoogstens 2 punten (`|Pi_Y'| ≤ 2`). -/
private theorem s6_eq2_piY_card_le_two {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hs2 : (S6 F L).card = 2) :
    ((Pi F L) \ S6 F L).card ≤ 2 := by
  classical
  let Y' : Finset P := (univ \ L) \ S6 F L
  have hY'5 : Y'.card = 5 := by
    rw [card_sdiff_of_subset (show S6 F L ⊆ univ \ L from filter_subset _ _), card_outside_seven h6, hs2]
  let R2 : Finset P := L.filter (fun a => r F L a = 2)
  have hr_le2 : ∀ a ∈ L, r F L a ≤ 2 := fun a ha => by have := r_le_of_s6_card g h6 ha; omega
  let Pset : Finset P := (Pi F L) \ S6 F L
  -- Elk punt y ∈ Pset ligt in Y', heeft o(y) = 5 (dus deg_Anc(y) ≤ 1) en wordt gemist door een a ∈ R2!
  have hP_sub : Pset ⊆ Y' := fun y hy => by
    obtain ⟨hyPi, hyS⟩ := mem_sdiff.1 hy
    exact mem_sdiff.2 ⟨(mem_filter.1 hyPi).1, hyS⟩
  have hP_deg : ∀ y ∈ Pset, (thru (Anc F L) y).card ≤ 1 ∧ ∃ a ∈ R2, ¬ covered F L a y := by
    intro y hy
    obtain ⟨hyPi, hyS⟩ := mem_sdiff.1 hy
    obtain ⟨hyX, a, haL, ha_dem, hneed⟩ := mem_filter.1 hyPi
    have hyL : y ∉ L := (mem_sdiff.1 hyX).2
    have ho_le5 : o F L y ≤ 5 := by
      have hb := outside_budget g hyL; rw [card_outside_seven h6] at hb
      have hne6 : o F L y ≠ 6 := fun h => hyS (mem_s6.2 ⟨hyL, h⟩)
      omega
    have hr_le := hr_le2 a haL
    unfold need at hneed
    have hra2 : r F L a = 2 := by omega
    have ho5 : o F L y = 5 := by omega
    have hb := outside_budget g hyL; rw [card_outside_seven h6] at hb
    refine ⟨by omega, a, mem_filter.2 ⟨haL, hra2⟩, (mem_filter.1 ha_dem).2.2⟩
  -- Elk a ∈ R2 dekt minstens 4 punten van Y', dus mist hoogstens 1 punt van Y'!
  have hmiss_le1 : ∀ a ∈ R2, (Y'.filter (fun y => ¬ covered F L a y)).card ≤ 1 := by
    intro a ha
    have haL : a ∈ L := (mem_filter.1 ha).1
    obtain ⟨M1, M2, hM12, hTa⟩ := card_eq_two.1 (mem_filter.1 ha).2
    have hM1A : M1 ∈ Anc F L := (mem_thru.1 (hTa ▸ mem_insert_self _ _)).1
    have hM2A : M2 ∈ Anc F L := (mem_thru.1 (hTa ▸ mem_insert_of_mem (mem_singleton_self _))).1
    have hM1a : a ∈ M1 := (mem_thru.1 (hTa ▸ mem_insert_self _ _)).2
    have hM2a : a ∈ M2 := (mem_thru.1 (hTa ▸ mem_insert_of_mem (mem_singleton_self _))).2
    have hdisj : Disjoint (M1 \ L) (M2 \ L) := by
      rw [disjoint_left]; intro z hz1 hz2
      have hza : z ≠ a := fun h => (mem_sdiff.1 hz1).2 (h ▸ haL)
      exact hM12 (g.eq (mem_filter.1 hM1A).1 (mem_filter.1 hM2A).1
        hza (mem_sdiff.1 hz1).1 hM1a (mem_sdiff.1 hz2).1 hM2a)
    have hsub : (M1 \ L) ∪ (M2 \ L) ⊆ Y'.filter (fun y => covered F L a y) := by
      intro z hz; rcases mem_union.1 hz with h | h
      · exact mem_filter.2 ⟨mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 h).2⟩,
          fun hS => s6_not_mem_anc g h6 hS hM1A (mem_sdiff.1 h).1⟩, ⟨M1, hM1A, hM1a, (mem_sdiff.1 h).1⟩⟩
      · exact mem_filter.2 ⟨mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 h).2⟩,
          fun hS => s6_not_mem_anc g h6 hS hM2A (mem_sdiff.1 h).1⟩, ⟨M2, hM2A, hM2a, (mem_sdiff.1 h).1⟩⟩
    have hcov4 : 4 ≤ (Y'.filter (fun y => covered F L a y)).card := by
      have h1 := two_sdiff g (mem_union_left _ hM1A)
      have h2 := two_sdiff g (mem_union_left _ hM2A)
      have := card_le_card hsub; rw [card_union_of_disjoint hdisj] at this; omega
    have hsplit := card_filter_add_card_filter_not (s := Y') (fun y => covered F L a y)
    omega
  -- Dubbele telling over paren (a, y) ∈ R2 × Pset met ¬ covered a y:
  by_cases hR0 : R2.card = 0
  · have hP0 : Pset = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro y hy
      obtain ⟨_, a, ha, _⟩ := hP_deg y hy
      rw [card_eq_zero.1 hR0] at ha; exact notMem_empty _ ha
    change Pset.card ≤ 2; rw [hP0]; simp
  by_cases hR1 : R2.card = 1
  · obtain ⟨a, haEq⟩ := card_eq_one.1 hR1
    have haR : a ∈ R2 := haEq ▸ mem_singleton_self a
    have hsub : Pset ⊆ Y'.filter (fun y => ¬ covered F L a y) := fun y hy => by
      obtain ⟨_, b, hb, hnc⟩ := hP_deg y hy
      rw [haEq, mem_singleton] at hb; subst hb
      exact mem_filter.2 ⟨hP_sub hy, hnc⟩
    exact ((card_le_card hsub).trans (hmiss_le1 a haR)).trans (by omega)
  · -- |R2| ≥ 2: elk y ∈ Pset heeft hoogstens 1 ankerlijn, dus wordt door minstens |R2| - 1 ankers uit R2 gemist!
    have hR2ge : 2 ≤ R2.card := by omega
    have hper_y : ∀ y ∈ Pset, R2.card - 1 ≤ (R2.filter (fun a => ¬ covered F L a y)).card := by
      intro y hy
      have hdeg1 := (hP_deg y hy).1
      have hcov_le1 : (R2.filter (fun a => covered F L a y)).card ≤ 1 := by
        apply card_le_one.2; intro a1 ha1 a2 ha2
        obtain ⟨M1, hM1A, ha1M, hyM1⟩ := (mem_filter.1 ha1).2
        obtain ⟨M2, hM2A, ha2M, hyM2⟩ := (mem_filter.1 ha2).2
        have hM12 : M1 = M2 := card_le_one.1 hdeg1 _ (mem_thru.2 ⟨hM1A, hyM1⟩) _ (mem_thru.2 ⟨hM2A, hyM2⟩)
        subst hM12
        by_contra hne
        have hM1L : M1 = L := g.eq (mem_filter.1 hM1A).1 hL hne ha1M ha2M
          (mem_filter.1 (mem_filter.1 ha1).1).1 (mem_filter.1 (mem_filter.1 ha2).1).1
        exact (mem_sdiff.1 (mem_sdiff.1 (hP_sub hy)).1).2 (hM1L ▸ hyM1)
      have hsplit := card_filter_add_card_filter_not (s := R2) (fun a => covered F L a y)
      omega
    -- Som over Pset ≤ som over R2:
    have hlow : Pset.card * (R2.card - 1) ≤
        ∑ y ∈ Pset, (R2.filter (fun a => ¬ covered F L a y)).card := by
      have := card_nsmul_le_sum Pset (fun y => (R2.filter (fun a => ¬ covered F L a y)).card)
        (R2.card - 1) hper_y
      exact this
    have hswap : ∑ y ∈ Pset, (R2.filter (fun a => ¬ covered F L a y)).card =
        ∑ a ∈ R2, (Pset.filter (fun y => ¬ covered F L a y)).card := by
      simp_rw [card_eq_sum_ones, sum_filter]
      exact sum_comm
    have hup : ∑ a ∈ R2, (Pset.filter (fun y => ¬ covered F L a y)).card ≤ R2.card := by
      calc ∑ a ∈ R2, (Pset.filter (fun y => ¬ covered F L a y)).card
          ≤ ∑ a ∈ R2, 1 := sum_le_sum fun a ha =>
            (card_le_card (filter_subset_filter _ hP_sub)).trans (hmiss_le1 a ha)
        _ = R2.card := by simp
    have hprod : Pset.card * (R2.card - 1) ≤ R2.card := hlow.trans (hswap ▸ hup)
    -- Als R2.card = 2: Pset.card * 1 ≤ 2; als R2.card ≥ 3: Pset.card * 2 ≤ R2.card ≤ ... wacht:
    -- 3 * (R2.card - 1) = 3 * R2.card - 3 > R2.card voor ALLE R2.card ≥ 2!
    change Pset.card ≤ 2
    by_contra hgt
    have hge3 : 3 ≤ Pset.card := by omega
    have h3 : 3 * (R2.card - 1) ≤ R2.card := (Nat.mul_le_mul_right (R2.card - 1) hge3).trans hprod
    omega

/-- In een 5-punts buitenverzameling `Y'` heeft `H_{Y'}` hoogstens 10 lijnen. -/
private theorem hy5_card_le_ten {F : Finset Line} {L : Line}
    (g : Space F) (Y' : Finset P) (hY'5 : Y'.card = 5)
    (HY : Finset Line) (hHY_sub : ∀ M ∈ HY, M ∈ F ∧ 2 ≤ (M \ L).card ∧ M \ L ⊆ Y') :
    HY.card ≤ 10 := by
  have h10 : (Y'.powersetCard 2).card = 10 := by rw [card_powersetCard, hY'5]; decide
  rw [← h10]
  refine countVia HY (Y'.powersetCard 2) (fun M e => e ⊆ M \ L) ?_ ?_
  · intro M hM
    obtain ⟨_, h2, hsub⟩ := hHY_sub M hM
    obtain ⟨e, hesub, he2⟩ := exists_subset_card_eq h2
    exact ⟨e, mem_powersetCard.2 ⟨hesub.trans hsub, he2⟩, hesub⟩
  · intro M hM N hN e he heM heN
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 he).2
    exact g.eq (hHY_sub M hM).1 (hHY_sub N hN).1 huv
      (mem_sdiff.1 (heM (mem_insert_self _ _))).1
      (mem_sdiff.1 (heM (mem_insert_of_mem (mem_singleton_self _)))).1
      (mem_sdiff.1 (heN (mem_insert_self _ _))).1
      (mem_sdiff.1 (heN (mem_insert_of_mem (mem_singleton_self _)))).1

theorem s6_eq2_colorable {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hK : 0 < K F L) (hs2 : (S6 F L).card = 2) :
    EFL13Completion.Colorable F := by
  classical
  obtain ⟨s0, s1, hs01, hS6eq⟩ := card_eq_two.1 hs2
  have hs0 : s0 ∈ S6 F L := hS6eq ▸ mem_insert_self _ _
  have hs1 : s1 ∈ S6 F L := hS6eq ▸ mem_insert_of_mem (mem_singleton_self _)
  let Y' : Finset P := (univ \ L) \ S6 F L
  have hY'5 : Y'.card = 5 := by
    rw [card_sdiff_of_subset (show S6 F L ⊆ univ \ L from filter_subset _ _), card_outside_seven h6, hs2]
  have hY'eq : Y' = (univ \ L) \ {s0, s1} := by simp only [Y', hS6eq]
  have hs0_not_Y' : s0 ∉ Y' := fun h => (mem_sdiff.1 h).2 hs0
  have hs1_not_Y' : s1 ∉ Y' := fun h => (mem_sdiff.1 h).2 hs1
  have hr_le2 : ∀ a ∈ L, r F L a ≤ 2 := fun a ha => by have := r_le_of_s6_card g h6 ha; omega
  let R2 : Finset P := L.filter (fun a => r F L a = 2)
  have hR2_nonempty : R2.Nonempty := by
    obtain ⟨a, haL, ha2⟩ := exists_r_ge_two_of_k_pos g h6 hK
    exact ⟨a, mem_filter.2 ⟨haL, le_antisymm (hr_le2 a haL) ha2⟩⟩
  let HY : Finset Line := (Hp F L).filter (fun M => M ≠ L ∧ M \ L ⊆ Y')
  have hHY_spec : ∀ M ∈ HY, M ∈ F ∧ 2 ≤ (M \ L).card ∧ M \ L ⊆ Y' := by
    intro M hM
    obtain ⟨hMHp, hMne, hsub⟩ := mem_filter.1 hM
    refine ⟨(mem_filter.1 hMHp).1, ?_, hsub⟩
    rcases hp_cases hMHp with rfl | hA | hO
    · exact absurd rfl hMne
    · exact two_sdiff g (mem_union_left _ hA)
    · exact two_sdiff g (mem_union_right _ hO)
  have hHY_le10 : HY.card ≤ 10 := hy5_card_le_ten g Y' hY'5 HY hHY_spec
  have hAnc_in_HY : ∀ M ∈ Anc F L, M ∈ HY := by
    intro M hMA
    have h2 := two_sdiff g (mem_union_left _ hMA)
    have hMHp : M ∈ Hp F L := mem_filter.2 ⟨(mem_filter.1 hMA).1, Or.inr h2⟩
    have hne : M ≠ L := fun h => by rw [h, sdiff_self] at h2; simp at h2
    exact mem_filter.2 ⟨hMHp, hne, fun z hz =>
      mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩,
        fun hzS => s6_not_mem_anc g h6 hzS hMA (mem_sdiff.1 hz).1⟩⟩
  have hR2_le5 : R2.card ≤ 5 := by
    have hdisj : (R2 : Set P).PairwiseDisjoint (fun a => thru (Anc F L) a) := by
      intro a ha b hb hab
      rw [Function.onFun, disjoint_left]; intro M hMa hMb
      have hMne : M ≠ L := fun h => by
        have := two_sdiff g (mem_union_left _ (mem_thru.1 hMa).1); rw [h, sdiff_self] at this; simp at this
      exact hMne (g.eq (mem_filter.1 (mem_thru.1 hMa).1).1 hL hab
        (mem_thru.1 hMa).2 (mem_thru.1 hMb).2 (mem_filter.1 ha).1 (mem_filter.1 hb).1)
    have hbi : R2.biUnion (fun a => thru (Anc F L) a) ⊆ HY := by
      intro M hM; obtain ⟨a, _, hMa⟩ := mem_biUnion.1 hM; exact hAnc_in_HY M (mem_thru.1 hMa).1
    have hsum : (R2.biUnion (fun a => thru (Anc F L) a)).card = 2 * R2.card := by
      rw [card_biUnion hdisj]
      have hcongr : ∑ a ∈ R2, (thru (Anc F L) a).card = ∑ _a ∈ R2, 2 :=
        sum_congr rfl (fun a ha => (mem_filter.1 ha).2)
      rw [hcongr, sum_const]
      change R2.card * 2 = 2 * R2.card; omega
    have := (card_le_card hbi).trans hHY_le10; omega
  have hu_le5 : u F L ≤ 5 := by
    obtain ⟨a0, ha0⟩ := hR2_nonempty
    have hpos : 1 ≤ (L.filter (fun a => 0 < r F L a)).card :=
      card_pos.2 ⟨a0, mem_filter.2 ⟨(mem_filter.1 ha0).1, by have := (mem_filter.1 ha0).2; omega⟩⟩
    unfold u; omega
  -- Kernbouwer: gegeven een geldige keuze (y5, y6, M0, Cg, a1, a2?) bouwt direct de hele kleuring!
  -- We formuleren dit één keer als herbruikbare lokale stelling:
  have build_of_plan :
      ∀ (y5 y6 : P), y5 ∈ Y' → y6 ∈ Y' → y5 ≠ y6 →
      ∀ (M0 : Finset Line), M0 ⊆ Out F L →
        (∀ M ∈ M0, M \ L ⊆ Y' \ {y5, y6}) →
        (∀ M ∈ M0, ∀ N ∈ M0, M ≠ N → Disjoint M N) →
      ∀ (Cg : Finset Line), Cg ⊆ HY \ M0 →
        (∀ M ∈ Cg, ∀ N ∈ Cg, M ≠ N → Disjoint M N) →
      (∀ y ∈ (Pi F L) \ S6 F L, y = y5 ∨ y = y6 ∨ ∃ M ∈ M0, y ∈ M) →
      (u F L > 0 → ∀ x ∈ D6 F L, x ∈ S6 F L ∨ x = y5 ∨ x = y6 ∨
        (∃ M ∈ M0, x ∈ M) ∨ (∃ N ∈ Cg, x ∈ N)) →
      (u F L > 0 → u F L ≤
        ((univ \ L).filter (fun x =>
          (∀ N ∈ Cg, x ∉ N) ∧
          (x ∈ D6 F L → x ∈ S6 F L ∨ x = y5 ∨ x = y6 ∨ ∃ M ∈ M0, x ∈ M))).card) →
      -- Maximaal 2 verschillende R2-ankers raken Cg; als een 2e anker a2 ∈ R2 Cg raakt,
      -- dan heeft a2 een overgebleven lijn M2_a2 ∈ HY \ (M0 ∪ Cg) die twee verschillende punten
      -- (p0 ∈ Y' \ {y5}, p1 ∈ Y' \ {y6}) mijdt:
      (∃ a1 ∈ R2,
        (∀ a ∈ R2.erase a1,
          (∃ N1 ∈ thru (Anc F L) a, N1 ∉ Cg) ∧
          (∀ N ∈ thru (Anc F L) a, N ∈ Cg →
            ∀ N' ∈ thru (Anc F L) a, N' ≠ N →
              ∃ p0 ∈ Y'.erase y5, ∃ p1 ∈ Y'.erase y6, p0 ≠ p1 ∧ p0 ∉ N' ∧ p1 ∉ N')) ∧
        (R2.filter (fun a => a ≠ a1 ∧ ∃ N ∈ thru (Anc F L) a, N ∈ Cg)).card ≤ 1) →
      EFL13Completion.Colorable F := by
    intro y5 y6 hy5 hy6 hy56 M0 hM0_out hM0_sub hM0_disj Cg hCg_sub hCg_disj
      hPi_cov hD6_cov hGpm_card hR2_plan
    obtain ⟨a1, ha1R2, hR2_ok, hbad_le1⟩ := hR2_plan
    -- Elke lijn in M0 ligt in HY (want M0 ⊆ Out F L en M \ L ⊆ Y'):
    have hM0_HY : M0 ⊆ HY := by
      intro M hM
      have hMO := hM0_out hM
      have h2 := two_sdiff g (mem_union_right _ hMO)
      have hne : M ≠ L := fun h => by rw [h, sdiff_self] at h2; simp at h2
      exact mem_filter.2 ⟨mem_filter.2 ⟨(mem_filter.1 hMO).1, Or.inr h2⟩, hne,
        (hM0_sub M hM).trans sdiff_subset⟩
    -- Unieke kleuren in {2..11} voor HY_rem := HY \ (M0 ∪ Cg):
    let HY_rem : Finset Line := HY \ (M0 ∪ Cg)
    have hHYrem_le10 : HY_rem.card ≤ 10 := (card_le_card sdiff_subset).trans hHY_le10
    let eHY : HY_rem ≃ Fin HY_rem.card := HY_rem.equivFin
    let colHY (M : Line) : Fin 13 :=
      if h : M ∈ HY_rem then ⟨(eHY ⟨M, h⟩).val + 2, by have := (eHY ⟨M, h⟩).isLt; omega⟩ else 12
    have hcolHY_ge2 : ∀ M ∈ HY_rem, 2 ≤ (colHY M).val ∧ (colHY M).val ≤ 11 := fun M hM => by
      simp only [colHY, dite_eq_left hM]; have := (eHY ⟨M, hM⟩).isLt; omega
    have hcolHY_inj : ∀ M ∈ HY_rem, ∀ N ∈ HY_rem, colHY M = colHY N → M = N := by
      intro M hM N hN hEq
      simp only [colHY, dite_eq_left hM, dite_eq_left hN] at hEq
      have hval : eHY ⟨M, hM⟩ = eHY ⟨N, hN⟩ := by apply Fin.ext; have := Fin.ext_iff.1 hEq; dsimp at this; omega
      exact congrArg Subtype.val (eHY.injective hval)
    -- Kies de lijn M1_a1 van a1 in HY_rem (a1 heeft 2 lijnen in Anc, hoogstens 1 in Cg wegens hCg_disj!):
    have hex_a1 : ∃ M1 ∈ thru (Anc F L) a1, M1 ∈ HY_rem := by
      obtain ⟨A, B, hAB, hTa⟩ := card_eq_two.1 (mem_filter.1 ha1R2).2
      have hA : A ∈ thru (Anc F L) a1 := hTa ▸ mem_insert_self _ _
      have hB : B ∈ thru (Anc F L) a1 := hTa ▸ mem_insert_of_mem (mem_singleton_self _)
      have hAnotM0 : A ∉ M0 := fun h => disjoint_left.1 anc_disjoint_out (mem_thru.1 hA).1 (hM0_out h)
      have hBnotM0 : B ∉ M0 := fun h => disjoint_left.1 anc_disjoint_out (mem_thru.1 hB).1 (hM0_out h)
      by_cases hACg : A ∈ Cg
      · have hBnotCg : B ∉ Cg := fun hBCg =>
          disjoint_left.1 (hCg_disj A hACg B hBCg hAB) (mem_thru.1 hA).2 (mem_thru.1 hB).2
        exact ⟨B, hB, mem_sdiff.2 ⟨hAnc_in_HY B (mem_thru.1 hB).1, by simp [hBnotM0, hBnotCg]⟩⟩
      · exact ⟨A, hA, mem_sdiff.2 ⟨hAnc_in_HY A (mem_thru.1 hA).1, by simp [hAnotM0, hACg]⟩⟩
    obtain ⟨M1_a1, hM1_a1_thru, hM1_a1_rem⟩ := hex_a1
    -- Wijs aan de overige R2' := R2.erase a1 (|R2'| ≤ 4) disjuncte paren (f0 a ∈ Y'\y5, f1 a ∈ Y'\y6) toe!
    let R2' : Finset P := R2.erase a1
    have hR2'_le4 : R2'.card ≤ 4 := by rw [card_erase_of_mem ha1R2]; omega
    -- Bouw een concrete 4-paar-toewijzing (p0 k, p1 k) zonder vaste punten op Y'\y5 × Y'\y6,
    -- met slot 0 gereserveerd voor een eventuele a2 ∈ R2' die Cg raakt:
    have hex_f01 : ∃ (f0 f1 : P → P),
        (∀ a ∈ R2', f0 a ∈ Y'.erase y5 ∧ f1 a ∈ Y'.erase y6 ∧ f0 a ≠ f1 a) ∧
        (∀ a ∈ R2', ∀ b ∈ R2', f0 a = f0 b → a = b) ∧
        (∀ a ∈ R2', ∀ b ∈ R2', f1 a = f1 b → a = b) ∧
        (∀ a ∈ R2', ∃ N0 ∈ thru (Anc F L) a, N0 ∈ HY_rem ∧ f0 a ∉ N0) ∧
        (∀ a ∈ R2', ∃ N1 ∈ thru (Anc F L) a, N1 ∈ HY_rem ∧ f1 a ∉ N1) := by
      -- Hulplemma: voor elke p0 ∈ Y'\y5, p1 ∈ Y'\y6 met p0 ≠ p1 bestaat een bijectieve matching
      -- (g0, g1) : Fin 4 → P × P van Y'\y5 en Y'\y6 met g0 0 = p0, g1 0 = p1 en ∀ k, g0 k ≠ g1 k!
      have hex_bij : ∀ p0 ∈ Y'.erase y5, ∀ p1 ∈ Y'.erase y6, p0 ≠ p1 →
          ∃ g0 g1 : Fin 4 → P,
            g0 0 = p0 ∧ g1 0 = p1 ∧
            (∀ k : Fin 4, g0 k ∈ Y'.erase y5 ∧ g1 k ∈ Y'.erase y6 ∧ g0 k ≠ g1 k) ∧
            Function.Injective g0 ∧ Function.Injective g1 := by
        intro p0 hp0 p1 hp1 hp01
        -- Op de overige 3 punten A := (Y'.erase y5).erase p0 en B := (Y'.erase y6).erase p1 geldt |A| = |B| = 3:
        let A : Finset P := (Y'.erase y5).erase p0
        let B : Finset P := (Y'.erase y6).erase p1
        have hA3 : A.card = 3 := by rw [card_erase_of_mem hp0, card_erase_of_mem hy5, hY'5]
        have hB3 : B.card = 3 := by rw [card_erase_of_mem hp1, card_erase_of_mem hy6, hY'5]
        -- |A ∩ B| ∈ {1, 2, 3}: in elk geval heeft A × B \ diag een perfecte matching van grootte 3!
        -- Bewijs: tel |A \ B| = |B \ A| ∈ {0, 1, 2}:
        -- • |A \ B| = 0 (A = B = {u, v, w}): cyclische verschuiving (u,v),(v,w),(w,u)!
        -- • |A \ B| = 1 (A = {a, u, v}, B = {b, u, v}): (a,u),(u,v),(v,b)!
        -- • |A \ B| = 2 (A = {a1, a2, u}, B = {b1, b2, u}): (a1,b1),(a2,u),(u,b2)!
        have hex3 : ∃ h0 h1 : Fin 3 → P,
            (∀ i : Fin 3, h0 i ∈ A ∧ h1 i ∈ B ∧ h0 i ≠ h1 i) ∧
            Function.Injective h0 ∧ Function.Injective h1 := by
          have hAB_inter_pos : 1 ≤ (A ∩ B).card := by
            have hAsub : A ⊆ Y' := (erase_subset _ _).trans (erase_subset _ _)
            have hBsub : B ⊆ Y' := (erase_subset _ _).trans (erase_subset _ _)
            have hu : (A ∪ B).card ≤ 5 := (card_le_card (union_subset hAsub hBsub)).trans (by omega)
            have := card_union_add_card_inter A B; omega
          have hsdiff_eq : (A \ B).card = (B \ A).card := by
            have h1 := card_sdiff_add_card_inter A B
            have h2 := card_sdiff_add_card_inter B A
            rw [inter_comm] at h2; omega
          have hle2 : (A \ B).card ≤ 2 := by have := card_sdiff_add_card_inter A B; omega
          by_cases h0c : (A \ B).card = 0
          · have hAB : A = B := by
              have hsub : A ⊆ B := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h0c)
              exact eq_of_subset_of_card_le hsub (by omega)
            let eA : Fin 3 ≃ A := (A.equivFin.trans (finCongr hA3)).symm
            refine ⟨fun i => (eA i).val, fun i => (eA (i + 1)).val, fun i => ?_, ?_, ?_⟩
            · refine ⟨(eA i).property, hAB ▸ (eA (i + 1)).property, fun h => ?_⟩
              have hEq := eA.injective (Subtype.ext h)
              fin_cases i <;> simp at hEq
            · intro i j h; exact eA.injective (Subtype.ext h)
            · intro i j h
              have hEq := eA.injective (Subtype.ext h)
              fin_cases i <;> fin_cases j <;> simp at hEq ⊢
          by_cases h1c : (A \ B).card = 1
          · obtain ⟨a, haEq⟩ := card_eq_one.1 h1c
            obtain ⟨b, hbEq⟩ := card_eq_one.1 (show (B \ A).card = 1 by omega)
            have hI2 : (A ∩ B).card = 2 := by have := card_sdiff_add_card_inter A B; omega
            obtain ⟨u, v, huv, hIEq⟩ := card_eq_two.1 hI2
            have haA : a ∈ A := (mem_sdiff.1 (haEq ▸ mem_singleton_self a)).1
            have haB : a ∉ B := (mem_sdiff.1 (haEq ▸ mem_singleton_self a)).2
            have hbB : b ∈ B := (mem_sdiff.1 (hbEq ▸ mem_singleton_self b)).1
            have hbA : b ∉ A := (mem_sdiff.1 (hbEq ▸ mem_singleton_self b)).2
            have huI : u ∈ A ∩ B := hIEq ▸ mem_insert_self _ _
            have hvI : v ∈ A ∩ B := hIEq ▸ mem_insert_of_mem (mem_singleton_self _)
            have hau : a ≠ u := fun h => haB (h ▸ (mem_inter.1 huI).2)
            have hav : a ≠ v := fun h => haB (h ▸ (mem_inter.1 hvI).2)
            have hbu : b ≠ u := fun h => hbA (h ▸ (mem_inter.1 huI).1)
            have hbv : b ≠ v := fun h => hbA (h ▸ (mem_inter.1 hvI).1)
            let h0 : Fin 3 → P := fun i => match i with | 0 => a | 1 => u | 2 => v
            let h1 : Fin 3 → P := fun i => match i with | 0 => u | 1 => v | 2 => b
            refine ⟨h0, h1, fun i => ?_, ?_, ?_⟩
            · match i with
              | 0 => exact ⟨haA, (mem_inter.1 huI).2, hau⟩
              | 1 => exact ⟨(mem_inter.1 huI).1, (mem_inter.1 hvI).2, huv⟩
              | 2 => exact ⟨(mem_inter.1 hvI).1, hbB, hbv.symm⟩
            · intro i j h; fin_cases i <;> fin_cases j <;> simp [h0, hau, hav, huv, hau.symm, hav.symm, huv.symm] at h ⊢
            · intro i j h; fin_cases i <;> fin_cases j <;> simp [h1, huv, hbu, hbv, huv.symm, hbu.symm, hbv.symm] at h ⊢
          · have h2c : (A \ B).card = 2 := by omega
            obtain ⟨a1', a2', ha12, haEq⟩ := card_eq_two.1 h2c
            obtain ⟨b1', b2', hb12, hbEq⟩ := card_eq_two.1 (show (B \ A).card = 2 by omega)
            have hI1 : (A ∩ B).card = 1 := by have := card_sdiff_add_card_inter A B; omega
            obtain ⟨u, huEq⟩ := card_eq_one.1 hI1
            have ha1A := (mem_sdiff.1 (haEq ▸ mem_insert_self _ _)).1
            have ha1B := (mem_sdiff.1 (haEq ▸ mem_insert_self _ _)).2
            have ha2A := (mem_sdiff.1 (haEq ▸ mem_insert_of_mem (mem_singleton_self _))).1
            have ha2B := (mem_sdiff.1 (haEq ▸ mem_insert_of_mem (mem_singleton_self _))).2
            have hb1B := (mem_sdiff.1 (hbEq ▸ mem_insert_self _ _)).1
            have hb1A := (mem_sdiff.1 (hbEq ▸ mem_insert_self _ _)).2
            have hb2B := (mem_sdiff.1 (hbEq ▸ mem_insert_of_mem (mem_singleton_self _))).1
            have hb2A := (mem_sdiff.1 (hbEq ▸ mem_insert_of_mem (mem_singleton_self _))).2
            have huI : u ∈ A ∩ B := huEq ▸ mem_singleton_self u
            have ha1b1 : a1' ≠ b1' := fun h => ha1B (h ▸ hb1B)
            have ha1u : a1' ≠ u := fun h => ha1B (h ▸ (mem_inter.1 huI).2)
            have ha2u : a2' ≠ u := fun h => ha2B (h ▸ (mem_inter.1 huI).2)
            have hb1u : b1' ≠ u := fun h => hb1A (h ▸ (mem_inter.1 huI).1)
            have hb2u : b2' ≠ u := fun h => hb2A (h ▸ (mem_inter.1 huI).1)
            let h0 : Fin 3 → P := fun i => match i with | 0 => a1' | 1 => a2' | 2 => u
            let h1 : Fin 3 → P := fun i => match i with | 0 => b1' | 1 => u | 2 => b2'
            refine ⟨h0, h1, fun i => ?_, ?_, ?_⟩
            · match i with
              | 0 => exact ⟨ha1A, hb1B, ha1b1⟩
              | 1 => exact ⟨ha2A, (mem_inter.1 huI).2, ha2u⟩
              | 2 => exact ⟨(mem_inter.1 huI).1, hb2B, hb2u.symm⟩
            · intro i j h; fin_cases i <;> fin_cases j <;> simp [h0, ha12, ha1u, ha2u, ha12.symm, ha1u.symm, ha2u.symm] at h ⊢
            · intro i j h; fin_cases i <;> fin_cases j <;> simp [h1, hb12, hb1u, hb2u, hb12.symm, hb1u.symm, hb2u.symm] at h ⊢
        obtain ⟨h0, h1, hprop3, hinj0, hinj1⟩ := hex3
        let g0 : Fin 4 → P := fun k => match k with | 0 => p0 | 1 => h0 0 | 2 => h0 1 | 3 => h0 2
        let g1 : Fin 4 → P := fun k => match k with | 0 => p1 | 1 => h1 0 | 2 => h1 1 | 3 => h1 2
        refine ⟨g0, g1, rfl, rfl, fun k => ?_, ?_, ?_⟩
        · match k with
          | 0 => exact ⟨hp0, hp1, hp01⟩
          | 1 => exact ⟨(mem_erase.1 (hprop3 0).1).2, (mem_erase.1 (hprop3 0).2.1).2, (hprop3 0).2.2⟩
          | 2 => exact ⟨(mem_erase.1 (hprop3 1).1).2, (mem_erase.1 (hprop3 1).2.1).2, (hprop3 1).2.2⟩
          | 3 => exact ⟨(mem_erase.1 (hprop3 2).1).2, (mem_erase.1 (hprop3 2).2.1).2, (hprop3 2).2.2⟩
        · intro i j h
          have hne0 : ∀ r : Fin 3, h0 r ≠ p0 := fun r => (mem_erase.1 (hprop3 r).1).1
          match i, j with
          | 0, 0 => rfl
          | 0, 1 => exact absurd h.symm (hne0 0)
          | 0, 2 => exact absurd h.symm (hne0 1)
          | 0, 3 => exact absurd h.symm (hne0 2)
          | 1, 0 => exact absurd h (hne0 0)
          | 2, 0 => exact absurd h (hne0 1)
          | 3, 0 => exact absurd h (hne0 2)
          | 1, 1 => rfl | 2, 2 => rfl | 3, 3 => rfl
          | 1, 2 => exact absurd (hinj0 h) (by decide)
          | 1, 3 => exact absurd (hinj0 h) (by decide)
          | 2, 1 => exact absurd (hinj0 h) (by decide)
          | 2, 3 => exact absurd (hinj0 h) (by decide)
          | 3, 1 => exact absurd (hinj0 h) (by decide)
          | 3, 2 => exact absurd (hinj0 h) (by decide)
        · intro i j h
          have hne1 : ∀ r : Fin 3, h1 r ≠ p1 := fun r => (mem_erase.1 (hprop3 r).2.1).1
          match i, j with
          | 0, 0 => rfl
          | 0, 1 => exact absurd h.symm (hne1 0)
          | 0, 2 => exact absurd h.symm (hne1 1)
          | 0, 3 => exact absurd h.symm (hne1 2)
          | 1, 0 => exact absurd h (hne1 0)
          | 2, 0 => exact absurd h (hne1 1)
          | 3, 0 => exact absurd h (hne1 2)
          | 1, 1 => rfl | 2, 2 => rfl | 3, 3 => rfl
          | 1, 2 => exact absurd (hinj1 h) (by decide)
          | 1, 3 => exact absurd (hinj1 h) (by decide)
          | 2, 1 => exact absurd (hinj1 h) (by decide)
          | 2, 3 => exact absurd (hinj1 h) (by decide)
          | 3, 1 => exact absurd (hinj1 h) (by decide)
          | 3, 2 => exact absurd (hinj1 h) (by decide)
      -- Als een anker a ∈ R2' geen enkele lijn in Cg heeft, mijdt elke y ∈ Y' minstens één van zijn 2 lijnen in HY_rem!
      have hclean_avoid : ∀ a ∈ R2', (∀ N ∈ thru (Anc F L) a, N ∉ Cg) → ∀ p ∈ Y',
          ∃ N ∈ thru (Anc F L) a, N ∈ HY_rem ∧ p ∉ N := by
        intro a ha hnoCg p hp
        obtain ⟨A, B, hAB, hTa⟩ := card_eq_two.1 (mem_filter.1 (mem_of_mem_erase ha)).2
        have hA : A ∈ thru (Anc F L) a := hTa ▸ mem_insert_self _ _
        have hB : B ∈ thru (Anc F L) a := hTa ▸ mem_insert_of_mem (mem_singleton_self _)
        have hAnotM0 : A ∉ M0 := fun h => disjoint_left.1 anc_disjoint_out (mem_thru.1 hA).1 (hM0_out h)
        have hBnotM0 : B ∉ M0 := fun h => disjoint_left.1 anc_disjoint_out (mem_thru.1 hB).1 (hM0_out h)
        have hArem : A ∈ HY_rem := mem_sdiff.2 ⟨hAnc_in_HY A (mem_thru.1 hA).1, by simp [hAnotM0, hnoCg A hA]⟩
        have hBrem : B ∈ HY_rem := mem_sdiff.2 ⟨hAnc_in_HY B (mem_thru.1 hB).1, by simp [hBnotM0, hnoCg B hB]⟩
        by_cases hpA : p ∈ A
        · refine ⟨B, hB, hBrem, fun hpB => ?_⟩
          have haL : a ∈ L := (mem_filter.1 (mem_of_mem_erase ha)).1
          have hpa : p ≠ a := fun h => (mem_sdiff.1 (mem_sdiff.1 hp).1).2 (h ▸ haL)
          exact hAB (g.eq (mem_filter.1 (mem_thru.1 hA).1).1 (mem_filter.1 (mem_thru.1 hB).1).1 hpa
            hpA (mem_thru.1 hA).2 hpB (mem_thru.1 hB).2)
        · exact ⟨A, hA, hArem, hpA⟩
      -- Splits op of een (unieke) a2 ∈ R2' Cg raakt:
      let Bad := R2.filter (fun a => a ≠ a1 ∧ ∃ N ∈ thru (Anc F L) a, N ∈ Cg)
      by_cases hBad : Bad.Nonempty
      · obtain ⟨a2, ha2B⟩ := hBad
        have ha2R2' : a2 ∈ R2' := mem_erase.2 ⟨(mem_filter.1 ha2B).2.1, (mem_filter.1 ha2B).1⟩
        obtain ⟨N_cg, hNcg_thru, hNcg_in⟩ := (mem_filter.1 ha2B).2.2
        obtain ⟨N_ok, hNok_thru, hNok_notCg⟩ := (hR2_ok a2 ha2R2').1
        have hNne : N_ok ≠ N_cg := fun h => hNok_notCg (h ▸ hNcg_in)
        have hNok_notM0 : N_ok ∉ M0 := fun h => disjoint_left.1 anc_disjoint_out (mem_thru.1 hNok_thru).1 (hM0_out h)
        have hNok_rem : N_ok ∈ HY_rem := mem_sdiff.2 ⟨hAnc_in_HY N_ok (mem_thru.1 hNok_thru).1,
          by simp [hNok_notM0, hNok_notCg]⟩
        obtain ⟨p0, hp0, p1, hp1, hp01, hp0N, hp1N⟩ :=
          (hR2_ok a2 ha2R2').2 N_cg hNcg_thru hNcg_in N_ok hNok_thru hNne
        obtain ⟨g0, g1, hg00, hg10, hgprop, hginj0, hginj1⟩ := hex_bij p0 hp0 p1 hp1 hp01
        let R2'' := R2'.erase a2
        have hR2''_le3 : R2''.card ≤ 3 := by rw [card_erase_of_mem ha2R2']; omega
        let eR'' := R2''.equivFin
        let idxR (a : P) : Fin 4 :=
          if a = a2 then 0
          else if h : a ∈ R2'' then ⟨(eR'' ⟨a, h⟩).val + 1, by have := (eR'' ⟨a, h⟩).isLt; omega⟩
          else 0
        have hidxR_inj : ∀ a ∈ R2', ∀ b ∈ R2', idxR a = idxR b → a = b := by
          intro a ha b hb hEq
          by_cases ha2 : a = a2 <;> by_cases hb2 : b = a2
          · exact ha2.trans hb2.symm
          · have hb'' : b ∈ R2'' := mem_erase.2 ⟨hb2, hb⟩
            simp only [idxR, ite_eq_left ha2, ite_eq_right hb2, dite_eq_left hb''] at hEq
            have := Fin.ext_iff.1 hEq; dsimp at this; omega
          · have ha'' : a ∈ R2'' := mem_erase.2 ⟨ha2, ha⟩
            simp only [idxR, ite_eq_right ha2, dite_eq_left ha'', ite_eq_left hb2] at hEq
            have := Fin.ext_iff.1 hEq; dsimp at this; omega
          · have ha'' : a ∈ R2'' := mem_erase.2 ⟨ha2, ha⟩
            have hb'' : b ∈ R2'' := mem_erase.2 ⟨hb2, hb⟩
            simp only [idxR, ite_eq_right ha2, dite_eq_left ha'', ite_eq_right hb2, dite_eq_left hb''] at hEq
            have hv : eR'' ⟨a, ha''⟩ = eR'' ⟨b, hb''⟩ := by
              apply Fin.ext; have := Fin.ext_iff.1 hEq; dsimp at this; omega
            exact congrArg Subtype.val (eR''.injective hv)
        refine ⟨fun a => g0 (idxR a), fun a => g1 (idxR a),
          fun a _ => hgprop (idxR a),
          fun a ha b hb h => hidxR_inj a ha b hb (hginj0 h),
          fun a ha b hb h => hidxR_inj a ha b hb (hginj1 h), ?_, ?_⟩
        · intro a ha
          by_cases ha2 : a = a2
          · subst ha2; simp only [idxR, ite_true, hg00]; exact ⟨N_ok, hNok_thru, hNok_rem, hp0N⟩
          · have hnoCg : ∀ N ∈ thru (Anc F L) a, N ∉ Cg := fun N hN hNCg => ha2 (card_le_one.1 hbad_le1
              a (mem_filter.2 ⟨mem_of_mem_erase ha, (mem_erase.1 ha).1, N, hN, hNCg⟩) a2 ha2B)
            exact hclean_avoid a ha hnoCg _ (mem_of_mem_erase (hgprop (idxR a)).1)
        · intro a ha
          by_cases ha2 : a = a2
          · subst ha2; simp only [idxR, ite_true, hg10]; exact ⟨N_ok, hNok_thru, hNok_rem, hp1N⟩
          · have hnoCg : ∀ N ∈ thru (Anc F L) a, N ∉ Cg := fun N hN hNCg => ha2 (card_le_one.1 hbad_le1
              a (mem_filter.2 ⟨mem_of_mem_erase ha, (mem_erase.1 ha).1, N, hN, hNCg⟩) a2 ha2B)
            exact hclean_avoid a ha hnoCg _ (mem_of_mem_erase (hgprop (idxR a)).2.1)
      · -- Geen enkele a ∈ R2' raakt Cg!
        have hp0_ex : ∃ p0 ∈ Y'.erase y5, ∃ p1 ∈ Y'.erase y6, p0 ≠ p1 := by
          obtain ⟨p0, hp0⟩ := card_pos.1 (by rw [card_erase_of_mem hy5, hY'5]; omega : 0 < (Y'.erase y5).card)
          obtain ⟨p1, hp1, hp10⟩ := exists_mem_ne (s := Y'.erase y6) (by rw [card_erase_of_mem hy6, hY'5]; omega) p0
          exact ⟨p0, hp0, p1, hp1, hp10.symm⟩
        obtain ⟨p0, hp0, p1, hp1, hp01⟩ := hp0_ex
        obtain ⟨g0, g1, _, _, hgprop, hginj0, hginj1⟩ := hex_bij p0 hp0 p1 hp1 hp01
        let eR' := R2'.equivFin
        let idxR (a : P) : Fin 4 :=
          if h : a ∈ R2' then Fin.castLE hR2'_le4 (eR' ⟨a, h⟩) else 0
        have hidxR_inj : ∀ a ∈ R2', ∀ b ∈ R2', idxR a = idxR b → a = b := by
          intro a ha b hb hEq
          simp only [idxR, dite_eq_left ha, dite_eq_left hb] at hEq
          exact congrArg Subtype.val (eR'.injective (Fin.castLE_injective _ hEq))
        have hnoCg : ∀ a ∈ R2', ∀ N ∈ thru (Anc F L) a, N ∉ Cg := fun a ha N hN hNCg =>
          hBad ⟨a, mem_filter.2 ⟨mem_of_mem_erase ha, (mem_erase.1 ha).1, N, hN, hNCg⟩⟩
        refine ⟨fun a => g0 (idxR a), fun a => g1 (idxR a),
          fun a _ => hgprop (idxR a),
          fun a ha b hb h => hidxR_inj a ha b hb (hginj0 h),
          fun a ha b hb h => hidxR_inj a ha b hb (hginj1 h),
          fun a ha => hclean_avoid a ha (hnoCg a ha) _ (mem_of_mem_erase (hgprop (idxR a)).1),
          fun a ha => hclean_avoid a ha (hnoCg a ha) _ (mem_of_mem_erase (hgprop (idxR a)).2.1)⟩
    obtain ⟨f0, f1, hfprop, hfinj0, hfinj1, hfN0, hfN1⟩ := hex_f01
    let N0 (a : P) : Line := if h : a ∈ R2' then Classical.choose (hfN0 a h) else ∅
    let N1 (a : P) : Line := if h : a ∈ R2' then Classical.choose (hfN1 a h) else ∅
    have hN0_spec : ∀ a ∈ R2', N0 a ∈ thru (Anc F L) a ∧ N0 a ∈ HY_rem ∧ f0 a ∉ N0 a := fun a ha => by
      simp only [N0, dite_eq_left ha]; exact Classical.choose_spec (hfN0 a ha)
    have hN1_spec : ∀ a ∈ R2', N1 a ∈ thru (Anc F L) a ∧ N1 a ∈ HY_rem ∧ f1 a ∉ N1 a := fun a ha => by
      simp only [N1, dite_eq_left ha]; exact Classical.choose_spec (hfN1 a ha)
    -- Bouw S_init en c_init:
    let E0 : Finset Line := R2'.image (fun a => ({f0 a, s0} : Line))
    let E1 : Finset Line := R2'.image (fun a => ({f1 a, s1} : Line))
    let S_init : Finset Line :=
      insert L (insert {y5, s0} (insert {y6, s1} (insert {s0, s1} (HY ∪ E0 ∪ E1))))
    have hOut_in_Hp : ∀ M ∈ Out F L, M ∈ Hp F L := fun M hM =>
      mem_filter.2 ⟨(mem_filter.1 hM).1, Or.inr (two_sdiff g (mem_union_right _ hM))⟩
    have hy5L : y5 ∉ L := (mem_sdiff.1 (mem_sdiff.1 hy5).1).2
    have hy6L : y6 ∉ L := (mem_sdiff.1 (mem_sdiff.1 hy6).1).2
    have hy5_s0 : y5 ≠ s0 := fun h => (mem_sdiff.1 hy5).2 (h ▸ hs0)
    have hy6_s1 : y6 ≠ s1 := fun h => (mem_sdiff.1 hy6).2 (h ▸ hs1)
    have hSinit_sub : S_init ⊆ Hp F L := by
      intro M hM
      rcases mem_insert.1 hM with rfl | hM
      · exact mem_filter.2 ⟨hL, Or.inl rfl⟩
      rcases mem_insert.1 hM with rfl | hM
      · rw [pair_comm]; exact hOut_in_Hp _ (s6_pair_out g hL h6 hs0 hy5L hy5_s0.symm)
      rcases mem_insert.1 hM with rfl | hM
      · rw [pair_comm]; exact hOut_in_Hp _ (s6_pair_out g hL h6 hs1 hy6L hy6_s1.symm)
      rcases mem_insert.1 hM with rfl | hM
      · exact hOut_in_Hp _ (s6_pair_out g hL h6 hs0 (mem_s6.1 hs1).1 hs01)
      rcases mem_union.1 hM with hM | hM
      · rcases mem_union.1 hM with hM | hM
        · exact (mem_filter.1 hM).1
        · obtain ⟨a, ha, rfl⟩ := mem_image.1 hM
          have hy := mem_of_mem_erase (hfprop a ha).1
          rw [pair_comm]
          exact hOut_in_Hp _ (s6_pair_out g hL h6 hs0 (mem_sdiff.1 (mem_sdiff.1 hy).1).2
            (fun h => (mem_sdiff.1 hy).2 (h ▸ hs0)))
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hM
        have hy := mem_of_mem_erase (hfprop a ha).2.1
        rw [pair_comm]
        exact hOut_in_Hp _ (s6_pair_out g hL h6 hs1 (mem_sdiff.1 (mem_sdiff.1 hy).1).2
          (fun h => (mem_sdiff.1 hy).2 (h ▸ hs1)))
    let c_init : Line → Fin 13 := fun M =>
      if M = L ∨ M = {y5, s0} ∨ M = {y6, s1} ∨ M ∈ M0 then 0
      else if M ∈ Cg then 1
      else if M = {s0, s1} then colHY M1_a1
      else if M ∈ HY_rem then colHY M
      else if h0 : ∃ a ∈ R2', M = {f0 a, s0} then colHY (N0 (Classical.choose h0))
      else if h1 : ∃ a ∈ R2', M = {f1 a, s1} then colHY (N1 (Classical.choose h1))
      else 12
    -- Hulpeigenschappen om c_init te evalueren op elke klasse van S_init:
    have hnot_in_HY_of_s : ∀ M : Line, (s0 ∈ M ∨ s1 ∈ M) → M ∉ HY := fun M hs hM => by
      have hsub := (mem_filter.1 hM).2.2
      rcases hs with h | h
      · exact hs0_not_Y' (hsub (mem_sdiff.2 ⟨h, (mem_s6.1 hs0).1⟩))
      · exact hs1_not_Y' (hsub (mem_sdiff.2 ⟨h, (mem_s6.1 hs1).1⟩))
    have hnot_in_M0_of_s : ∀ M : Line, (s0 ∈ M ∨ s1 ∈ M) → M ∉ M0 := fun M hs hM =>
      hnot_in_HY_of_s M hs (hM0_HY hM)
    have hnot_in_Cg_of_s : ∀ M : Line, (s0 ∈ M ∨ s1 ∈ M) → M ∉ Cg := fun M hs hM =>
      hnot_in_HY_of_s M hs (mem_sdiff.1 (hCg_sub hM)).1
    have hpair_s0_inj : ∀ u v : P, u ∈ Y' → v ∈ Y' → ({u, s0} : Line) = {v, s0} → u = v := by
      intro u v hu _ hEq
      have hm : u ∈ ({v, s0} : Line) := hEq ▸ mem_insert_self _ _
      rcases mem_insert.1 hm with h | h
      · exact h
      · exact absurd (mem_singleton.1 h ▸ hu) hs0_not_Y'
    have hpair_s1_inj : ∀ u v : P, u ∈ Y' → v ∈ Y' → ({u, s1} : Line) = {v, s1} → u = v := by
      intro u v hu _ hEq
      have hm : u ∈ ({v, s1} : Line) := hEq ▸ mem_insert_self _ _
      rcases mem_insert.1 hm with h | h
      · exact h
      · exact absurd (mem_singleton.1 h ▸ hu) hs1_not_Y'
    have hc_L : c_init L = 0 := by simp [c_init]
    have hc_y5 : c_init {y5, s0} = 0 := by simp [c_init]
    have hc_y6 : c_init {y6, s1} = 0 := by simp [c_init]
    have hc_M0 : ∀ M ∈ M0, c_init M = 0 := fun M hM => by simp [c_init, hM]
    have hc_Cg : ∀ M ∈ Cg, c_init M = 1 := fun M hM => by
      have hMHY := (mem_sdiff.1 (hCg_sub hM)).1
      have hMnotM0 := (mem_sdiff.1 (hCg_sub hM)).2
      have hneL := (mem_filter.1 hMHY).2.1
      have hne5 : M ≠ {y5, s0} := fun h => hnot_in_HY_of_s _ (Or.inl (mem_insert_of_mem (mem_singleton_self _))) (h ▸ hMHY)
      have hne6 : M ≠ {y6, s1} := fun h => hnot_in_HY_of_s _ (Or.inr (mem_insert_of_mem (mem_singleton_self _))) (h ▸ hMHY)
      simp only [c_init, hneL, hne5, hne6, hMnotM0, or_self, ite_false, ite_eq_left hM]
    have hc_s01 : c_init {s0, s1} = colHY M1_a1 := by
      have hneL : ({s0, s1} : Line) ≠ L := fun h => (mem_s6.1 hs0).1 (h ▸ mem_insert_self _ _)
      have hne5 : ({s0, s1} : Line) ≠ {y5, s0} := fun h => by
        have : y5 ∈ ({s0, s1} : Line) := h ▸ mem_insert_self _ _
        rcases mem_insert.1 this with h1 | h1
        · exact hs0_not_Y' (h1 ▸ hy5)
        · exact hs1_not_Y' (mem_singleton.1 h1 ▸ hy5)
      have hne6 : ({s0, s1} : Line) ≠ {y6, s1} := fun h => by
        have : y6 ∈ ({s0, s1} : Line) := h ▸ mem_insert_self _ _
        rcases mem_insert.1 this with h1 | h1
        · exact hs0_not_Y' (h1 ▸ hy6)
        · exact hs1_not_Y' (mem_singleton.1 h1 ▸ hy6)
      have hnM0 := hnot_in_M0_of_s {s0, s1} (Or.inl (mem_insert_self _ _))
      have hnCg := hnot_in_Cg_of_s {s0, s1} (Or.inl (mem_insert_self _ _))
      simp only [c_init, hneL, hne5, hne6, hnM0, hnCg, or_self, ite_false, ite_true]
    have hc_HYrem : ∀ M ∈ HY_rem, c_init M = colHY M := fun M hM => by
      have hMHY := (mem_sdiff.1 hM).1
      have hnot := (mem_sdiff.1 hM).2
      have hneL := (mem_filter.1 hMHY).2.1
      have hnM0 : M ∉ M0 := fun h => hnot (mem_union_left _ h)
      have hnCg : M ∉ Cg := fun h => hnot (mem_union_right _ h)
      have hne5 : M ≠ {y5, s0} := fun h => hnot_in_HY_of_s _ (Or.inl (mem_insert_of_mem (mem_singleton_self _))) (h ▸ hMHY)
      have hne6 : M ≠ {y6, s1} := fun h => hnot_in_HY_of_s _ (Or.inr (mem_insert_of_mem (mem_singleton_self _))) (h ▸ hMHY)
      have hne01 : M ≠ {s0, s1} := fun h => hnot_in_HY_of_s _ (Or.inl (mem_insert_self _ _)) (h ▸ hMHY)
      simp only [c_init, hneL, hne5, hne6, hnM0, hnCg, hne01, or_self, ite_false, ite_eq_left hM]
    have hc_E0 : ∀ a ∈ R2', c_init {f0 a, s0} = colHY (N0 a) := fun a ha => by
      have hfY := mem_of_mem_erase (hfprop a ha).1
      have hfne5 := (mem_erase.1 (hfprop a ha).1).1
      have hneL : ({f0 a, s0} : Line) ≠ L := fun h => (mem_s6.1 hs0).1 (h ▸ mem_insert_of_mem (mem_singleton_self _))
      have hne5 : ({f0 a, s0} : Line) ≠ {y5, s0} := fun h => hfne5 (hpair_s0_inj _ _ hfY hy5 h)
      have hne6 : ({f0 a, s0} : Line) ≠ {y6, s1} := fun h => by
        have : s0 ∈ ({y6, s1} : Line) := h ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.1 this with h1 | h1
        · exact hs0_not_Y' (h1 ▸ hy6)
        · exact hs01 (mem_singleton.1 h1)
      have hnM0 := hnot_in_M0_of_s {f0 a, s0} (Or.inl (mem_insert_of_mem (mem_singleton_self _)))
      have hnCg := hnot_in_Cg_of_s {f0 a, s0} (Or.inl (mem_insert_of_mem (mem_singleton_self _)))
      have hne01 : ({f0 a, s0} : Line) ≠ {s0, s1} := fun h => by
        have : s1 ∈ ({f0 a, s0} : Line) := h.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.1 this with h1 | h1
        · exact hs1_not_Y' (h1 ▸ hfY)
        · exact hs01.symm (mem_singleton.1 h1)
      have hnHY : ({f0 a, s0} : Line) ∉ HY_rem := fun h =>
        hnot_in_HY_of_s _ (Or.inl (mem_insert_of_mem (mem_singleton_self _))) (mem_sdiff.1 h).1
      have hex : ∃ b ∈ R2', ({f0 a, s0} : Line) = {f0 b, s0} := ⟨a, ha, rfl⟩
      have hch : Classical.choose hex = a := by
        obtain ⟨hb, hEq⟩ := Classical.choose_spec hex
        exact (hfinj0 a ha _ hb (hpair_s0_inj _ _ hfY (mem_of_mem_erase (hfprop _ hb).1) hEq)).symm
      simp only [c_init, hneL, hne5, hne6, hnM0, hnCg, hne01, hnHY, or_self, ite_false, dite_eq_left hex, hch]
    have hc_E1 : ∀ a ∈ R2', c_init {f1 a, s1} = colHY (N1 a) := fun a ha => by
      have hfY := mem_of_mem_erase (hfprop a ha).2.1
      have hfne6 := (mem_erase.1 (hfprop a ha).2.1).1
      have hneL : ({f1 a, s1} : Line) ≠ L := fun h => (mem_s6.1 hs1).1 (h ▸ mem_insert_of_mem (mem_singleton_self _))
      have hne5 : ({f1 a, s1} : Line) ≠ {y5, s0} := fun h => by
        have : s1 ∈ ({y5, s0} : Line) := h ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.1 this with h1 | h1
        · exact hs1_not_Y' (h1 ▸ hy5)
        · exact hs01.symm (mem_singleton.1 h1)
      have hne6 : ({f1 a, s1} : Line) ≠ {y6, s1} := fun h => hfne6 (hpair_s1_inj _ _ hfY hy6 h)
      have hnM0 := hnot_in_M0_of_s {f1 a, s1} (Or.inr (mem_insert_of_mem (mem_singleton_self _)))
      have hnCg := hnot_in_Cg_of_s {f1 a, s1} (Or.inr (mem_insert_of_mem (mem_singleton_self _)))
      have hne01 : ({f1 a, s1} : Line) ≠ {s0, s1} := fun h => by
        have : s0 ∈ ({f1 a, s1} : Line) := h.symm ▸ mem_insert_self _ _
        rcases mem_insert.1 this with h1 | h1
        · exact hs0_not_Y' (h1 ▸ hfY)
        · exact hs01 (mem_singleton.1 h1)
      have hnHY : ({f1 a, s1} : Line) ∉ HY_rem := fun h =>
        hnot_in_HY_of_s _ (Or.inr (mem_insert_of_mem (mem_singleton_self _))) (mem_sdiff.1 h).1
      have hnE0 : ¬ ∃ b ∈ R2', ({f1 a, s1} : Line) = {f0 b, s0} := by
        rintro ⟨b, hb, hEq⟩
        have : s1 ∈ ({f0 b, s0} : Line) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.1 this with h1 | h1
        · exact hs1_not_Y' (h1 ▸ mem_of_mem_erase (hfprop b hb).1)
        · exact hs01.symm (mem_singleton.1 h1)
      have hex : ∃ b ∈ R2', ({f1 a, s1} : Line) = {f1 b, s1} := ⟨a, ha, rfl⟩
      have hch : Classical.choose hex = a := by
        obtain ⟨hb, hEq⟩ := Classical.choose_spec hex
        exact (hfinj1 a ha _ hb (hpair_s1_inj _ _ hfY (mem_of_mem_erase (hfprop _ hb).2.1) hEq)).symm
      simp only [c_init, hneL, hne5, hne6, hnM0, hnCg, hne01, hnHY, or_self, ite_false,
        dite_eq_right hnE0, dite_eq_left hex, hch]
    -- Properness van c_init op S_init (elke kleurklasse is puntdisjunct!):
    have hprop_init : ∀ M ∈ S_init, ∀ N ∈ S_init, M ≠ N → ¬ Disjoint M N → c_init M ≠ c_init N := by
      -- Geef elke lijn in S_init zijn exacte kleur en herleid gelijke kleur tot disjunctheid!
      intro M hM N hN hne hnd hEq
      -- Hulplemma: als twee lijnen van Anc in HY_rem gelijk zijn, hebben ze hetzelfde anker:
      have hanc_eq_of_eq : ∀ a b : P, a ∈ R2 → b ∈ R2 → ∀ A ∈ thru (Anc F L) a, ∀ B ∈ thru (Anc F L) b,
          A = B → a = b := fun a b ha hb A hA B hB hAB => by
        by_contra hne_ab
        have hAL : A = L := g.eq (mem_filter.1 (mem_thru.1 hA).1).1 hL hne_ab
          (mem_thru.1 hA).2 (hAB ▸ (mem_thru.1 hB).2) (mem_filter.1 ha).1 (mem_filter.1 hb).1
        have := two_sdiff g (mem_union_left _ (mem_thru.1 hA).1); rw [hAL, sdiff_self] at this; simp at this
      -- Splits op c_init M = 0, c_init M = 1, of c_init M ≥ 2:
      by_cases h0 : c_init M = 0
      · have h0N : c_init N = 0 := hEq.symm.trans h0
        -- Welke lijnen van S_init hebben kleur 0? Alleen L, {y5, s0}, {y6, s1}, en M0!
        have hcls0 : ∀ X ∈ S_init, c_init X = 0 → X = L ∨ X = {y5, s0} ∨ X = {y6, s1} ∨ X ∈ M0 := by
          intro X hXS hX0
          rcases mem_insert.1 hXS with rfl | hXS; · exact Or.inl rfl
          rcases mem_insert.1 hXS with rfl | hXS; · exact Or.inr (Or.inl rfl)
          rcases mem_insert.1 hXS with rfl | hXS; · exact Or.inr (Or.inr (Or.inl rfl))
          rcases mem_insert.1 hXS with rfl | hXS
          · rw [hc_s01] at hX0; have := (hcolHY_ge2 _ hM1_a1_rem).1; rw [hX0] at this; simp at this
          rcases mem_union.1 hXS with hXS | hXS
          · rcases mem_union.1 hXS with hXHY | hXE0
            · by_cases hXM0 : X ∈ M0; · exact Or.inr (Or.inr (Or.inr hXM0))
              by_cases hXCg : X ∈ Cg; · rw [hc_Cg X hXCg] at hX0; simp at hX0
              have hXrem : X ∈ HY_rem := mem_sdiff.2 ⟨hXHY, by simp [hXM0, hXCg]⟩
              rw [hc_HYrem X hXrem] at hX0; have := (hcolHY_ge2 X hXrem).1; rw [hX0] at this; simp at this
            · obtain ⟨a, ha, rfl⟩ := mem_image.1 hXE0
              rw [hc_E0 a ha] at hX0; have := (hcolHY_ge2 _ (hN0_spec a ha).2.1).1; rw [hX0] at this; simp at this
          · obtain ⟨a, ha, rfl⟩ := mem_image.1 hXS
            rw [hc_E1 a ha] at hX0; have := (hcolHY_ge2 _ (hN1_spec a ha).2.1).1; rw [hX0] at this; simp at this
        have hdisj_y5_y6 : Disjoint ({y5, s0} : Line) {y6, s1} := by
          rw [disjoint_left]; intro z hz1 hz2
          rcases mem_insert.1 hz1 with rfl | hz1 <;> rcases mem_insert.1 hz2 with h2 | h2
          · exact hy56 h2
          · exact hs1_not_Y' (mem_singleton.1 h2 ▸ hy5)
          · exact hs0_not_Y' (mem_singleton.1 hz1 ▸ h2 ▸ hy6)
          · exact hs01 ((mem_singleton.1 hz1).symm.trans (mem_singleton.1 h2))
        have hdisj_L_pair : ∀ u s : P, u ∉ L → s ∉ L → Disjoint L {u, s} := fun u s hu hs => by
          rw [disjoint_left]; intro z hzL hz
          rcases mem_insert.1 hz with rfl | hz
          · exact hu hzL
          · exact hs (mem_singleton.1 hz ▸ hzL)
        have hdisj_M0_pair : ∀ A ∈ M0, ∀ u s : P, (u = y5 ∨ u = y6) → (s = s0 ∨ s = s1) → Disjoint A {u, s} := by
          intro A hAM0 u s hu hs
          rw [disjoint_left]; intro z hzA hz
          have hzL : z ∉ L := disjoint_left.1 (mem_filter.1 (hM0_out hAM0)).2 hzA
          have hzSub := hM0_sub A hAM0 (mem_sdiff.2 ⟨hzA, hzL⟩)
          rcases mem_insert.1 hz with rfl | hz
          · exact (mem_sdiff.1 hzSub).2 (by rcases hu with rfl | rfl <;> simp)
          · rw [mem_singleton.1 hz] at hzSub
            rcases hs with rfl | rfl
            · exact hs0_not_Y' (mem_sdiff.1 hzSub).1
            · exact hs1_not_Y' (mem_sdiff.1 hzSub).1
        rcases hcls0 M hM h0 with rfl | rfl | rfl | hMM0 <;>
          rcases hcls0 N hN h0N with rfl | rfl | rfl | hNM0
        · exact hne rfl
        · exact hnd (hdisj_L_pair y5 s0 hy5L (mem_s6.1 hs0).1)
        · exact hnd (hdisj_L_pair y6 s1 hy6L (mem_s6.1 hs1).1)
        · exact hnd (mem_filter.1 (hM0_out hNM0)).2.symm
        · exact hnd (hdisj_L_pair y5 s0 hy5L (mem_s6.1 hs0).1).symm
        · exact hne rfl
        · exact hnd hdisj_y5_y6
        · exact hnd (hdisj_M0_pair N hNM0 y5 s0 (Or.inl rfl) (Or.inl rfl)).symm
        · exact hnd (hdisj_L_pair y6 s1 hy6L (mem_s6.1 hs1).1).symm
        · exact hnd hdisj_y5_y6.symm
        · exact hne rfl
        · exact hnd (hdisj_M0_pair N hNM0 y6 s1 (Or.inr rfl) (Or.inr rfl)).symm
        · exact hnd (mem_filter.1 (hM0_out hMM0)).2
        · exact hnd (hdisj_M0_pair M hMM0 y5 s0 (Or.inl rfl) (Or.inl rfl))
        · exact hnd (hdisj_M0_pair M hMM0 y6 s1 (Or.inr rfl) (Or.inr rfl))
        · exact hnd (hM0_disj M hMM0 N hNM0 hne)
      by_cases h1 : c_init M = 1
      · have h1N : c_init N = 1 := hEq.symm.trans h1
        have hcls1 : ∀ X ∈ S_init, c_init X = 1 → X ∈ Cg := by
          intro X hXS hX1
          rcases mem_insert.1 hXS with rfl | hXS; · rw [hc_L] at hX1; simp at hX1
          rcases mem_insert.1 hXS with rfl | hXS; · rw [hc_y5] at hX1; simp at hX1
          rcases mem_insert.1 hXS with rfl | hXS; · rw [hc_y6] at hX1; simp at hX1
          rcases mem_insert.1 hXS with rfl | hXS
          · rw [hc_s01] at hX1; have := (hcolHY_ge2 _ hM1_a1_rem).1; rw [hX1] at this; simp at this
          rcases mem_union.1 hXS with hXS | hXS
          · rcases mem_union.1 hXS with hXHY | hXE0
            · by_cases hXM0 : X ∈ M0; · rw [hc_M0 X hXM0] at hX1; simp at hX1
              by_cases hXCg : X ∈ Cg; · exact hXCg
              have hXrem : X ∈ HY_rem := mem_sdiff.2 ⟨hXHY, by simp [hXM0, hXCg]⟩
              rw [hc_HYrem X hXrem] at hX1; have := (hcolHY_ge2 X hXrem).1; rw [hX1] at this; simp at this
            · obtain ⟨a, ha, rfl⟩ := mem_image.1 hXE0
              rw [hc_E0 a ha] at hX1; have := (hcolHY_ge2 _ (hN0_spec a ha).2.1).1; rw [hX1] at this; simp at this
          · obtain ⟨a, ha, rfl⟩ := mem_image.1 hXS
            rw [hc_E1 a ha] at hX1; have := (hcolHY_ge2 _ (hN1_spec a ha).2.1).1; rw [hX1] at this; simp at this
        exact hnd (hCg_disj M (hcls1 M hM h1) N (hcls1 N hN h1N) hne)
      · -- Beide hebben kleur ≥ 2: classificeer elke lijn in S_init met kleur ≠ 0, 1:
        have hcls2 : ∀ X ∈ S_init, c_init X ≠ 0 → c_init X ≠ 1 →
            (X = {s0, s1} ∧ c_init X = colHY M1_a1) ∨
            (X ∈ HY_rem ∧ c_init X = colHY X) ∨
            (∃ a ∈ R2', X = {f0 a, s0} ∧ c_init X = colHY (N0 a)) ∨
            (∃ a ∈ R2', X = {f1 a, s1} ∧ c_init X = colHY (N1 a)) := by
          intro X hXS hX0 hX1
          rcases mem_insert.1 hXS with rfl | hXS; · exact absurd hc_L hX0
          rcases mem_insert.1 hXS with rfl | hXS; · exact absurd hc_y5 hX0
          rcases mem_insert.1 hXS with rfl | hXS; · exact absurd hc_y6 hX0
          rcases mem_insert.1 hXS with rfl | hXS; · exact Or.inl ⟨rfl, hc_s01⟩
          rcases mem_union.1 hXS with hXS | hXS
          · rcases mem_union.1 hXS with hXHY | hXE0
            · by_cases hXM0 : X ∈ M0; · exact absurd (hc_M0 X hXM0) hX0
              by_cases hXCg : X ∈ Cg; · exact absurd (hc_Cg X hXCg) hX1
              have hXrem : X ∈ HY_rem := mem_sdiff.2 ⟨hXHY, by simp [hXM0, hXCg]⟩
              exact Or.inr (Or.inl ⟨hXrem, hc_HYrem X hXrem⟩)
            · obtain ⟨a, ha, rfl⟩ := mem_image.1 hXE0
              exact Or.inr (Or.inr (Or.inl ⟨a, ha, rfl, hc_E0 a ha⟩))
          · obtain ⟨a, ha, rfl⟩ := mem_image.1 hXS
            exact Or.inr (Or.inr (Or.inr ⟨a, ha, rfl, hc_E1 a ha⟩))
        have h0N : c_init N ≠ 0 := fun h => h0 (hEq.trans h)
        have h1N : c_init N ≠ 1 := fun h => h1 (hEq.trans h)
        -- Helper: {s0, s1} is disjunct van elke lijn in HY_rem!
        have hdisj_s01_HY : ∀ A ∈ HY_rem, Disjoint ({s0, s1} : Line) A := fun A hA => by
          rw [disjoint_left]; intro z hz hzA
          have hAHY := (mem_sdiff.1 hA).1
          rcases mem_insert.1 hz with rfl | hz
          · exact hnot_in_HY_of_s A (Or.inl hzA) hAHY
          · exact hnot_in_HY_of_s A (Or.inr (mem_singleton.1 hz ▸ hzA)) hAHY
        -- Helper: {p, s} met p ∈ Y' en p ∉ A ∈ HY_rem is disjunct van A!
        have hdisj_ps_HY : ∀ A ∈ HY_rem, ∀ p s : P, p ∉ A → (s = s0 ∨ s = s1) → Disjoint ({p, s} : Line) A := by
          intro A hA p s hp hs
          rw [disjoint_left]; intro z hz hzA
          rcases mem_insert.1 hz with rfl | hz
          · exact hp hzA
          · rw [mem_singleton.1 hz] at hzA
            exact hnot_in_HY_of_s A (by rcases hs with rfl | rfl <;> [exact Or.inl hzA; exact Or.inr hzA])
              (mem_sdiff.1 hA).1
        rcases hcls2 M hM h0 h1 with ⟨rfl, hcM⟩ | ⟨hMrem, hcM⟩ | ⟨a, ha, rfl, hcM⟩ | ⟨a, ha, rfl, hcM⟩ <;>
          rcases hcls2 N hN h0N h1N with ⟨rfl, hcN⟩ | ⟨hNrem, hcN⟩ | ⟨b, hb, rfl, hcN⟩ | ⟨b, hb, rfl, hcN⟩
        · exact hne rfl
        · exact hnd (hdisj_s01_HY N hNrem)
        · have hM1N : M1_a1 = N0 b := hcolHY_inj _ hM1_a1_rem _ (hN0_spec b hb).2.1 (hcM.symm.trans (hEq.trans hcN))
          exact (mem_erase.1 hb).1 (hanc_eq_of_eq a1 b ha1R2 (mem_of_mem_erase hb) _ hM1_a1_thru _ (hN0_spec b hb).1 hM1N).symm
        · have hM1N : M1_a1 = N1 b := hcolHY_inj _ hM1_a1_rem _ (hN1_spec b hb).2.1 (hcM.symm.trans (hEq.trans hcN))
          exact (mem_erase.1 hb).1 (hanc_eq_of_eq a1 b ha1R2 (mem_of_mem_erase hb) _ hM1_a1_thru _ (hN1_spec b hb).1 hM1N).symm
        · exact hnd (hdisj_s01_HY M hMrem).symm
        · exact hne (hcolHY_inj M hMrem N hNrem (hcM.symm.trans (hEq.trans hcN)))
        · have hMN : M = N0 b := hcolHY_inj M hMrem _ (hN0_spec b hb).2.1 (hcM.symm.trans (hEq.trans hcN))
          exact hnd (hdisj_ps_HY M hMrem (f0 b) s0 (hMN ▸ (hN0_spec b hb).2.2) (Or.inl rfl)).symm
        · have hMN : M = N1 b := hcolHY_inj M hMrem _ (hN1_spec b hb).2.1 (hcM.symm.trans (hEq.trans hcN))
          exact hnd (hdisj_ps_HY M hMrem (f1 b) s1 (hMN ▸ (hN1_spec b hb).2.2) (Or.inr rfl)).symm
        · have hNM : N0 a = M1_a1 := hcolHY_inj _ (hN0_spec a ha).2.1 _ hM1_a1_rem (hcM.symm.trans (hEq.trans hcN))
          exact (mem_erase.1 ha).1 (hanc_eq_of_eq a a1 (mem_of_mem_erase ha) ha1R2 _ (hN0_spec a ha).1 _ hM1_a1_thru hNM)
        · have hNM : N0 a = N := hcolHY_inj _ (hN0_spec a ha).2.1 N hNrem (hcM.symm.trans (hEq.trans hcN))
          exact hnd (hdisj_ps_HY N hNrem (f0 a) s0 (hNM ▸ (hN0_spec a ha).2.2) (Or.inl rfl))
        · have hNN : N0 a = N0 b := hcolHY_inj _ (hN0_spec a ha).2.1 _ (hN0_spec b hb).2.1 (hcM.symm.trans (hEq.trans hcN))
          have hab := hanc_eq_of_eq a b (mem_of_mem_erase ha) (mem_of_mem_erase hb) _ (hN0_spec a ha).1 _ (hN0_spec b hb).1 hNN
          exact hne (by rw [hab])
        · have hNN : N0 a = N1 b := hcolHY_inj _ (hN0_spec a ha).2.1 _ (hN1_spec b hb).2.1 (hcM.symm.trans (hEq.trans hcN))
          have hab := hanc_eq_of_eq a b (mem_of_mem_erase ha) (mem_of_mem_erase hb) _ (hN0_spec a ha).1 _ (hN1_spec b hb).1 hNN
          subst hab
          apply hnd; rw [disjoint_left]; intro z hz1 hz2
          rcases mem_insert.1 hz1 with rfl | hz1 <;> rcases mem_insert.1 hz2 with h2 | h2
          · exact (hfprop a ha).2.2 h2
          · exact hs1_not_Y' (mem_singleton.1 h2 ▸ mem_of_mem_erase (hfprop a ha).1)
          · exact hs0_not_Y' (mem_singleton.1 hz1 ▸ h2 ▸ mem_of_mem_erase (hfprop a ha).2.1)
          · exact hs01 ((mem_singleton.1 hz1).symm.trans (mem_singleton.1 h2))
        · have hNM : N1 a = M1_a1 := hcolHY_inj _ (hN1_spec a ha).2.1 _ hM1_a1_rem (hcM.symm.trans (hEq.trans hcN))
          exact (mem_erase.1 ha).1 (hanc_eq_of_eq a a1 (mem_of_mem_erase ha) ha1R2 _ (hN1_spec a ha).1 _ hM1_a1_thru hNM)
        · have hNM : N1 a = N := hcolHY_inj _ (hN1_spec a ha).2.1 N hNrem (hcM.symm.trans (hEq.trans hcN))
          exact hnd (hdisj_ps_HY N hNrem (f1 a) s1 (hNM ▸ (hN1_spec a ha).2.2) (Or.inr rfl))
        · have hNN : N1 a = N0 b := hcolHY_inj _ (hN1_spec a ha).2.1 _ (hN0_spec b hb).2.1 (hcM.symm.trans (hEq.trans hcN))
          have hab := hanc_eq_of_eq a b (mem_of_mem_erase ha) (mem_of_mem_erase hb) _ (hN1_spec a ha).1 _ (hN0_spec b hb).1 hNN
          subst hab
          apply hnd; rw [disjoint_left]; intro z hz1 hz2
          rcases mem_insert.1 hz1 with rfl | hz1 <;> rcases mem_insert.1 hz2 with h2 | h2
          · exact (hfprop a ha).2.2 h2.symm
          · exact hs0_not_Y' (mem_singleton.1 h2 ▸ mem_of_mem_erase (hfprop a ha).2.1)
          · exact hs1_not_Y' (mem_singleton.1 hz1 ▸ h2 ▸ mem_of_mem_erase (hfprop a ha).1)
          · exact hs01.symm ((mem_singleton.1 hz1).symm.trans (mem_singleton.1 h2))
        · have hNN : N1 a = N1 b := hcolHY_inj _ (hN1_spec a ha).2.1 _ (hN1_spec b hb).2.1 (hcM.symm.trans (hEq.trans hcN))
          have hab := hanc_eq_of_eq a b (mem_of_mem_erase ha) (mem_of_mem_erase hb) _ (hN1_spec a ha).1 _ (hN1_spec b hb).1 hNN
          exact hne (by rw [hab])
    -- Breid c_init gulzig uit over de ongebruikte sterranden in {2..12}:
    have hrem_stars : ∀ M ∈ Hp F L \ S_init,
        ∃ y ∈ (univ \ L) \ {s0, s1}, (M = {y, s0} ∧ y ≠ y5) ∨ (M = {y, s1} ∧ y ≠ y6) := by
      intro M hM
      obtain ⟨hMHp, hMnot⟩ := mem_sdiff.1 hM
      have hMneL : M ≠ L := fun h => hMnot (h ▸ mem_insert_self _ _)
      by_cases hs0M : s0 ∈ M
      · obtain ⟨y, hy, rfl⟩ := s6_line_eq_pair g hL h6 hs0 hMHp hs0M
        have hy1 : y ≠ s1 := fun h => hMnot (by rw [h]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
        have hyY : y ∈ (univ \ L) \ {s0, s1} := mem_sdiff.2 ⟨mem_of_mem_erase hy, by simp [(mem_erase.1 hy).1, hy1]⟩
        have hyne5 : y ≠ y5 := fun h => hMnot (by rw [h, pair_comm]; exact mem_insert_of_mem (mem_insert_self _ _))
        exact ⟨y, hyY, Or.inl ⟨pair_comm _ _, hyne5⟩⟩
      by_cases hs1M : s1 ∈ M
      · obtain ⟨y, hy, rfl⟩ := s6_line_eq_pair g hL h6 hs1 hMHp hs1M
        have hy0 : y ≠ s0 := fun h => hMnot (by rw [h, pair_comm]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
        have hyY : y ∈ (univ \ L) \ {s0, s1} := mem_sdiff.2 ⟨mem_of_mem_erase hy, by simp [(mem_erase.1 hy).1, hy0]⟩
        have hyne6 : y ≠ y6 := fun h => hMnot (by rw [h, pair_comm]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
        exact ⟨y, hyY, Or.inr ⟨pair_comm _ _, hyne6⟩⟩
      · exfalso; apply hMnot
        apply mem_insert_of_mem; apply mem_insert_of_mem; apply mem_insert_of_mem; apply mem_insert_of_mem
        apply mem_union_left; apply mem_union_left
        refine mem_filter.2 ⟨hMHp, hMneL, fun z hz => mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩, ?_⟩⟩
        rw [hS6eq]; intro hzS; rcases mem_insert.1 hzS with rfl | hzS
        · exact hs0M (mem_sdiff.1 hz).1
        · exact hs1M (mem_singleton.1 hzS ▸ (mem_sdiff.1 hz).1)
    obtain ⟨c0, hc0_keep, hc0_ge2, hc0_prop⟩ := greedy_extend_s6_stars g hL h6 hs0 hs1
      (hY'eq ▸ hy5) (hY'eq ▸ hy6) S_init hSinit_sub
      (mem_insert_of_mem (mem_insert_self _ _))
      (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
      hrem_stars c_init hc_y5 hc_y6 hprop_init
    -- Controleer dat c0 kleur 0 en kleur 1 exact op de gewenste plaatsen heeft:
    have hzero_at : ∀ x : P, (x ∈ S6 F L ∨ x = y5 ∨ x = y6 ∨ ∃ M ∈ M0, x ∈ M) → (0 : Fin 13) ∈ cols F L c0 x := by
      intro x hx
      rcases hx with hxS | hx5 | hx6 | ⟨M, hMM0, hxM⟩
      · rw [hS6eq] at hxS; rcases mem_insert.1 hxS with hxs0 | hxS
        · rw [hxs0]
          exact mem_image.2 ⟨{y5, s0}, mem_thru.2 ⟨hSinit_sub (mem_insert_of_mem (mem_insert_self _ _)),
            mem_insert_of_mem (mem_singleton_self _)⟩, by rw [hc0_keep _ (mem_insert_of_mem (mem_insert_self _ _)), hc_y5]⟩
        · rw [mem_singleton.1 hxS]
          exact mem_image.2 ⟨{y6, s1}, mem_thru.2 ⟨hSinit_sub (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))),
            mem_insert_of_mem (mem_singleton_self _)⟩, by rw [hc0_keep _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), hc_y6]⟩
      · rw [hx5]
        exact mem_image.2 ⟨{y5, s0}, mem_thru.2 ⟨hSinit_sub (mem_insert_of_mem (mem_insert_self _ _)),
          mem_insert_self _ _⟩, by rw [hc0_keep _ (mem_insert_of_mem (mem_insert_self _ _)), hc_y5]⟩
      · rw [hx6]
        exact mem_image.2 ⟨{y6, s1}, mem_thru.2 ⟨hSinit_sub (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))),
          mem_insert_self _ _⟩, by rw [hc0_keep _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), hc_y6]⟩
      · have hMS : M ∈ S_init := mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
          (mem_union_left _ (mem_union_left _ (hM0_HY hMM0))))))
        exact mem_image.2 ⟨M, mem_thru.2 ⟨hSinit_sub hMS, hxM⟩, by rw [hc0_keep M hMS, hc_M0 M hMM0]⟩
    have hone_iff : ∀ M ∈ Hp F L, c0 M = 1 → M ∈ Cg := by
      intro M hMHp hM1
      by_cases hMS : M ∈ S_init
      · rw [hc0_keep M hMS] at hM1
        rcases mem_insert.1 hMS with rfl | hMS; · rw [hc_L] at hM1; simp at hM1
        rcases mem_insert.1 hMS with rfl | hMS; · rw [hc_y5] at hM1; simp at hM1
        rcases mem_insert.1 hMS with rfl | hMS; · rw [hc_y6] at hM1; simp at hM1
        rcases mem_insert.1 hMS with rfl | hMS
        · rw [hc_s01] at hM1; have := (hcolHY_ge2 _ hM1_a1_rem).1; rw [hM1] at this; simp at this
        rcases mem_union.1 hMS with hMS | hMS
        · rcases mem_union.1 hMS with hMHY | hME0
          · by_cases hMM0 : M ∈ M0; · rw [hc_M0 M hMM0] at hM1; simp at hM1
            by_cases hMCg : M ∈ Cg; · exact hMCg
            have hMrem : M ∈ HY_rem := mem_sdiff.2 ⟨hMHY, by simp [hMM0, hMCg]⟩
            rw [hc_HYrem M hMrem] at hM1; have := (hcolHY_ge2 M hMrem).1; rw [hM1] at this; simp at this
          · obtain ⟨a, ha, rfl⟩ := mem_image.1 hME0
            rw [hc_E0 a ha] at hM1; have := (hcolHY_ge2 _ (hN0_spec a ha).2.1).1; rw [hM1] at this; simp at this
        · obtain ⟨a, ha, rfl⟩ := mem_image.1 hMS
          rw [hc_E1 a ha] at hM1; have := (hcolHY_ge2 _ (hN1_spec a ha).2.1).1; rw [hM1] at this; simp at this
      · have := hc0_ge2 M (mem_sdiff.2 ⟨hMHp, hMS⟩); rw [hM1] at this; simp at this
    -- Bouw pm voor Unused F L:
    have hex_pm : ∃ pm : P → P,
        (∀ a ∈ Unused F L, pm a ∉ L) ∧
        (∀ a ∈ Unused F L, ∀ b ∈ Unused F L, pm a = pm b → a = b) ∧
        (∀ a ∈ Unused F L, (1 : Fin 13) ∉ cols F L c0 (pm a)) ∧
        (∀ a ∈ Unused F L, (thru (Anc F L) (pm a)).card + o F L (pm a) = 6 →
          (0 : Fin 13) ∈ cols F L c0 (pm a)) := by
      by_cases hu0 : u F L = 0
      · have hUempty : Unused F L = ∅ := unused_eq_empty_of_u0 h6 hu0
        refine ⟨id, by simp [hUempty], by simp [hUempty], by simp [hUempty], by simp [hUempty]⟩
      · let Gpm := (univ \ L).filter (fun x =>
          (∀ N ∈ Cg, x ∉ N) ∧
          (x ∈ D6 F L → x ∈ S6 F L ∨ x = y5 ∨ x = y6 ∨ ∃ M ∈ M0, x ∈ M))
        refine exists_pm_of_good_set h6 c0 1 Gpm (filter_subset _ _) (hGpm_card (by omega)) ?_ ?_
        · intro x hx h1
          obtain ⟨M, hMthru, hMc⟩ := mem_image.1 h1
          exact (mem_filter.1 hx).2.1 M (hone_iff M (mem_thru.1 hMthru).1 hMc) (mem_thru.1 hMthru).2
        · intro x hx hd6
          exact hzero_at x ((mem_filter.1 hx).2.2 (mem_filter.2 ⟨(mem_filter.1 hx).1, hd6⟩))
    obtain ⟨pm, hpmX, hpminj, hG1, hG2⟩ := hex_pm
    refine colorable_of_assemble6 g hL h6 c0 (by rw [hc0_keep L (mem_insert_self _ _), hc_L])
      hc0_prop 1 (by decide) pm hpmX hpminj hG1 hG2 ?_ ?_
    · intro hUne x hxL hd6
      have hu_pos : 0 < u F L := by
        rw [← unused_card_eq_u h6]; exact card_pos.2 hUne
      rcases hD6_cov hu_pos x (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hxL⟩, hd6⟩) with
        h | h | h | h | ⟨N, hNCg, hxN⟩
      · left; exact hzero_at x (Or.inl h)
      · left; exact hzero_at x (Or.inr (Or.inl h))
      · left; exact hzero_at x (Or.inr (Or.inr (Or.inl h)))
      · left; exact hzero_at x (Or.inr (Or.inr (Or.inr h)))
      · right
        have hNS : N ∈ S_init := mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
          (mem_union_left _ (mem_union_left _ (mem_sdiff.1 (hCg_sub hNCg)).1)))))
        exact mem_image.2 ⟨N, mem_thru.2 ⟨hSinit_sub hNS, hxN⟩, by rw [hc0_keep N hNS, hc_Cg N hNCg]⟩
    · -- C1: r(a) + o(x) ≤ 6 + |cols a ∩ cols x| voor alle 1 ≤ r(a) en {a, x} ∈ F!
      intro a haL hra1 x hxL haxF
      have h0a : (0 : Fin 13) ∈ cols F L c0 a :=
        mem_image.2 ⟨L, mem_thru.2 ⟨mem_filter.2 ⟨hL, Or.inl rfl⟩, haL⟩,
          by rw [hc0_keep L (mem_insert_self _ _), hc_L]⟩
      by_cases hxS : x ∈ S6 F L
      · have ho6 : o F L x = 6 := (mem_s6.1 hxS).2
        have h0x : (0 : Fin 13) ∈ cols F L c0 x := hzero_at x (Or.inl hxS)
        have h0in : (0 : Fin 13) ∈ cols F L c0 a ∩ cols F L c0 x := mem_inter.2 ⟨h0a, h0x⟩
        by_cases hra2 : r F L a = 2
        · have haR2 : a ∈ R2 := mem_filter.2 ⟨haL, hra2⟩
          by_cases ha1 : a = a1
          · rw [ha1] at hra2 h0in ⊢
            have hM1S : M1_a1 ∈ S_init := mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
              (mem_union_left _ (mem_union_left _ (mem_sdiff.1 hM1_a1_rem).1)))))
            have hca : colHY M1_a1 ∈ cols F L c0 a1 :=
              mem_image.2 ⟨M1_a1, mem_thru.2 ⟨hSinit_sub hM1S, (mem_thru.1 hM1_a1_thru).2⟩,
                by rw [hc0_keep M1_a1 hM1S, hc_HYrem M1_a1 hM1_a1_rem]⟩
            have hs01S : ({s0, s1} : Line) ∈ S_init :=
              mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
            have hcx : colHY M1_a1 ∈ cols F L c0 x :=
              mem_image.2 ⟨{s0, s1}, mem_thru.2 ⟨hSinit_sub hs01S, hS6eq ▸ hxS⟩,
                by rw [hc0_keep _ hs01S, hc_s01]⟩
            have hne0 : colHY M1_a1 ≠ 0 := by have := (hcolHY_ge2 M1_a1 hM1_a1_rem).1; intro h; rw [h] at this; simp at this
            have h2 : 2 ≤ (cols F L c0 a1 ∩ cols F L c0 x).card := by
              rw [← card_pair hne0.symm]; apply card_le_card
              intro z hz; rcases mem_insert.1 hz with rfl | hz
              · exact h0in
              · rw [mem_singleton.1 hz]; exact mem_inter.2 ⟨hca, hcx⟩
            omega
          · have haR2' : a ∈ R2' := mem_erase.2 ⟨ha1, haR2⟩
            rw [hS6eq] at hxS; rcases mem_insert.1 hxS with hxs0 | hxS
            · rw [hxs0] at ho6 h0in ⊢
              have hNS : N0 a ∈ S_init := mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
                (mem_union_left _ (mem_union_left _ (mem_sdiff.1 (hN0_spec a haR2').2.1).1)))))
              have hES : ({f0 a, s0} : Line) ∈ S_init := mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
                (mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨a, haR2', rfl⟩))))))
              have hca : colHY (N0 a) ∈ cols F L c0 a :=
                mem_image.2 ⟨N0 a, mem_thru.2 ⟨hSinit_sub hNS, (mem_thru.1 (hN0_spec a haR2').1).2⟩,
                  by rw [hc0_keep _ hNS, hc_HYrem _ (hN0_spec a haR2').2.1]⟩
              have hcx : colHY (N0 a) ∈ cols F L c0 s0 :=
                mem_image.2 ⟨{f0 a, s0}, mem_thru.2 ⟨hSinit_sub hES, mem_insert_of_mem (mem_singleton_self _)⟩,
                  by rw [hc0_keep _ hES, hc_E0 a haR2']⟩
              have hne0 : colHY (N0 a) ≠ 0 := by have := (hcolHY_ge2 _ (hN0_spec a haR2').2.1).1; intro h; rw [h] at this; simp at this
              have h2 : 2 ≤ (cols F L c0 a ∩ cols F L c0 s0).card := by
                rw [← card_pair hne0.symm]; apply card_le_card
                intro z hz; rcases mem_insert.1 hz with rfl | hz
                · exact h0in
                · rw [mem_singleton.1 hz]; exact mem_inter.2 ⟨hca, hcx⟩
              omega
            · rw [mem_singleton.1 hxS] at ho6 h0in ⊢
              have hNS : N1 a ∈ S_init := mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
                (mem_union_left _ (mem_union_left _ (mem_sdiff.1 (hN1_spec a haR2').2.1).1)))))
              have hES : ({f1 a, s1} : Line) ∈ S_init := mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
                (mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨a, haR2', rfl⟩)))))
              have hca : colHY (N1 a) ∈ cols F L c0 a :=
                mem_image.2 ⟨N1 a, mem_thru.2 ⟨hSinit_sub hNS, (mem_thru.1 (hN1_spec a haR2').1).2⟩,
                  by rw [hc0_keep _ hNS, hc_HYrem _ (hN1_spec a haR2').2.1]⟩
              have hcx : colHY (N1 a) ∈ cols F L c0 s1 :=
                mem_image.2 ⟨{f1 a, s1}, mem_thru.2 ⟨hSinit_sub hES, mem_insert_of_mem (mem_singleton_self _)⟩,
                  by rw [hc0_keep _ hES, hc_E1 a haR2']⟩
              have hne0 : colHY (N1 a) ≠ 0 := by have := (hcolHY_ge2 _ (hN1_spec a haR2').2.1).1; intro h; rw [h] at this; simp at this
              have h2 : 2 ≤ (cols F L c0 a ∩ cols F L c0 s1).card := by
                rw [← card_pair hne0.symm]; apply card_le_card
                intro z hz; rcases mem_insert.1 hz with rfl | hz
                · exact h0in
                · rw [mem_singleton.1 hz]; exact mem_inter.2 ⟨hca, hcx⟩
              omega
        · have hr1 : r F L a = 1 := by have := hr_le2 a haL; omega
          have h1 : 1 ≤ (cols F L c0 a ∩ cols F L c0 x).card := card_pos.2 ⟨0, h0in⟩
          omega
      · -- x ∈ Y': r(a) ≤ 2, o(x) ≤ 5 → alleen bij r(a) = 2 en o(x) = 5 is kleur 0 nodig (en x ∈ Pi F L \ S6!)
        have ho_le5 : o F L x ≤ 5 := by
          have hb := outside_budget g hxL; rw [card_outside_seven h6] at hb
          have hne6 : o F L x ≠ 6 := fun h => hxS (mem_s6.2 ⟨hxL, h⟩)
          omega
        have hr_le := hr_le2 a haL
        by_cases hneed : r F L a + o F L x ≤ 6
        · omega
        · have hra2 : r F L a = 2 := by omega
          have ho5 : o F L x = 5 := by omega
          have hnc : ¬ covered F L a x := fun ⟨N, hNA, haN, hxN⟩ => not_pair g hNA haL hxL haN hxN haxF
          have hdem : (a, x) ∈ demand F L :=
            mem_filter.2 ⟨mem_product.2 ⟨haL, mem_sdiff.2 ⟨mem_univ _, hxL⟩⟩, show 0 < r F L a by omega, hnc⟩
          have hneed1 : 1 ≤ need F L a x := by unfold need; omega
          have hxPi : x ∈ (Pi F L) \ S6 F L :=
            mem_sdiff.2 ⟨mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hxL⟩, a, haL, hdem, hneed1⟩, hxS⟩
          have h0x : (0 : Fin 13) ∈ cols F L c0 x := hzero_at x (Or.inr (hPi_cov x hxPi))
          have h1 : 1 ≤ (cols F L c0 a ∩ cols F L c0 x).card := card_pos.2 ⟨0, mem_inter.2 ⟨h0a, h0x⟩⟩
          omega
  -- Nu passen we `build_of_plan` toe op de 3 mogelijke waarden van |D6| ∈ {2, 4, 7} (want |D6| ≥ 2 door S6,
  -- |D6| ∉ {5, 6} wegens `d6_card_ne_five_six`, en |D6| = 3 onmogelijk bij K > 0)!
  have hS6_sub_D6 : S6 F L ⊆ D6 F L := fun x hx => s6_mem_d6 g h6 hx
  have hD6_ge2 : 2 ≤ (D6 F L).card := hs2 ▸ card_le_card hS6_sub_D6
  have hD6_le7 : (D6 F L).card ≤ 7 := (card_le_card (filter_subset _ _)).trans (by rw [card_outside_seven h6])
  obtain ⟨hne5, hne6⟩ := d6_card_ne_five_six g h6
  -- |D6| = 3 is onmogelijk bij K > 0 (4-lijn Q op Y'\d laat geen 2 disjuncte lijnen in Y' toe!):
  have hD6_ne3 : (D6 F L).card ≠ 3 := by
    intro hD3
    obtain ⟨Q, hQHp, _, hQeq⟩ := d6_card_three_is_quad g h6 hD3
    have hQF : Q ∈ F := (mem_filter.1 hQHp).1
    obtain ⟨a0, ha0⟩ := hR2_nonempty
    obtain ⟨M1, M2, hM12, hTa⟩ := card_eq_two.1 (mem_filter.1 ha0).2
    have hM1A := (mem_thru.1 (hTa ▸ mem_insert_self _ _)).1
    have hM2A := (mem_thru.1 (hTa ▸ mem_insert_of_mem (mem_singleton_self _))).1
    have hM1a := (mem_thru.1 (hTa ▸ mem_insert_self _ _)).2
    have hM2a := (mem_thru.1 (hTa ▸ mem_insert_of_mem (mem_singleton_self _))).2
    have hdisj : Disjoint (M1 \ L) (M2 \ L) := by
      rw [disjoint_left]; intro z hz1 hz2
      have hza : z ≠ a0 := fun h => (mem_sdiff.1 hz1).2 (h ▸ (mem_filter.1 ha0).1)
      exact hM12 (g.eq (mem_filter.1 hM1A).1 (mem_filter.1 hM2A).1 hza
        (mem_sdiff.1 hz1).1 hM1a (mem_sdiff.1 hz2).1 hM2a)
    -- M1 \ L en M2 \ L zijn disjuncte deelverzamelingen van Y' (grootte 5), en Q \ L = (univ \ L) \ D6 ⊆ Y' (grootte 4)!
    -- Dus minstens één van M1, M2 snijdt Q \ L in ≥ 2 punten → gelijk aan Q; de ander ligt dan in Y'\Q (1 punt), onmogelijk!
    have hQsub : Q \ L ⊆ Y' := by
      rw [hQeq]; intro z hz; exact mem_sdiff.2 ⟨(mem_sdiff.1 hz).1, fun h => (mem_sdiff.1 hz).2 (hS6_sub_D6 h)⟩
    have hQ4 : (Q \ L).card = 4 := by
      rw [hQeq, card_sdiff_of_subset (show D6 F L ⊆ univ \ L from filter_subset _ _), card_outside_seven h6, hD3]
    have hD1 : (Y' \ (Q \ L)).card = 1 := by rw [card_sdiff_of_subset hQsub, hY'5, hQ4]
    have hM1Y : M1 \ L ⊆ Y' := (mem_filter.1 (hAnc_in_HY M1 hM1A)).2.2
    have hM2Y : M2 \ L ⊆ Y' := (mem_filter.1 (hAnc_in_HY M2 hM2A)).2.2
    have hge2_one : 2 ≤ ((M1 \ L) ∩ (Q \ L)).card ∨ 2 ≤ ((M2 \ L) ∩ (Q \ L)).card := by
      have h1 : (M1 \ L).card = ((M1 \ L) \ (Q \ L)).card + ((M1 \ L) ∩ (Q \ L)).card :=
        (card_sdiff_add_card_inter _ _).symm
      have h2 : (M2 \ L).card = ((M2 \ L) \ (Q \ L)).card + ((M2 \ L) ∩ (Q \ L)).card :=
        (card_sdiff_add_card_inter _ _).symm
      have hdisj_out : Disjoint ((M1 \ L) \ (Q \ L)) ((M2 \ L) \ (Q \ L)) :=
        hdisj.mono sdiff_subset sdiff_subset
      have hsub_out : ((M1 \ L) \ (Q \ L)) ∪ ((M2 \ L) \ (Q \ L)) ⊆ Y' \ (Q \ L) :=
        union_subset (sdiff_subset_sdiff hM1Y (Subset.refl _)) (sdiff_subset_sdiff hM2Y (Subset.refl _))
      have hout_le1 : ((M1 \ L) \ (Q \ L)).card + ((M2 \ L) \ (Q \ L)).card ≤ 1 := by
        rw [← card_union_of_disjoint hdisj_out]; exact (card_le_card hsub_out).trans (by omega)
      have hc1 := two_sdiff g (mem_union_left _ hM1A)
      have hc2 := two_sdiff g (mem_union_left _ hM2A)
      omega
    rcases hge2_one with h1 | h2
    · obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < ((M1 \ L) ∩ (Q \ L)).card by omega)
      have hEq : M1 = Q := g.eq (mem_filter.1 hM1A).1 hQF huv
        (mem_sdiff.1 (mem_inter.1 hu).1).1 (mem_sdiff.1 (mem_inter.1 hv).1).1
        (mem_sdiff.1 (mem_inter.1 hu).2).1 (mem_sdiff.1 (mem_inter.1 hv).2).1
      rw [hEq] at hdisj
      have hM2sub : M2 \ L ⊆ Y' \ (Q \ L) := fun z hz =>
        mem_sdiff.2 ⟨hM2Y hz, fun hQ => disjoint_left.1 hdisj hQ hz⟩
      have := (two_sdiff g (mem_union_left _ hM2A)).trans (card_le_card hM2sub); omega
    · obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < ((M2 \ L) ∩ (Q \ L)).card by omega)
      have hEq : M2 = Q := g.eq (mem_filter.1 hM2A).1 hQF huv
        (mem_sdiff.1 (mem_inter.1 hu).1).1 (mem_sdiff.1 (mem_inter.1 hv).1).1
        (mem_sdiff.1 (mem_inter.1 hu).2).1 (mem_sdiff.1 (mem_inter.1 hv).2).1
      rw [hEq] at hdisj
      have hM1sub : M1 \ L ⊆ Y' \ (Q \ L) := fun z hz =>
        mem_sdiff.2 ⟨hM1Y hz, fun hQ => disjoint_left.1 hdisj hz hQ⟩
      have := (two_sdiff g (mem_union_left _ hM1A)).trans (card_le_card hM1sub); omega
  -- Helper om y5, y6 ∈ Y' te kiezen met (Pi F L) \ S6 F L ⊆ {y5, y6}:
  have hex_y56_pi : ∃ y5 ∈ Y', ∃ y6 ∈ Y', y5 ≠ y6 ∧ (Pi F L) \ S6 F L ⊆ {y5, y6} := by
    have hPle2 := s6_eq2_piY_card_le_two g hL h6 hs2
    have hPsub : (Pi F L) \ S6 F L ⊆ Y' := fun y hy =>
      mem_sdiff.2 ⟨(mem_filter.1 (mem_sdiff.1 hy).1).1, (mem_sdiff.1 hy).2⟩
    have hex2 : ∃ S2 ⊆ Y', S2.card = 2 ∧ (Pi F L) \ S6 F L ⊆ S2 := by
      have hrem : 2 - ((Pi F L) \ S6 F L).card ≤ (Y' \ ((Pi F L) \ S6 F L)).card := by
        rw [card_sdiff_of_subset hPsub, hY'5]; omega
      obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq hrem
      refine ⟨((Pi F L) \ S6 F L) ∪ E, union_subset hPsub (hEsub.trans sdiff_subset), ?_, subset_union_left⟩
      rw [card_union_of_disjoint (disjoint_of_subset_right hEsub disjoint_sdiff_self_right), hEcard]; omega
    obtain ⟨S2, hS2sub, hS2c, hPsub2⟩ := hex2
    obtain ⟨y5, y6, hy56, rfl⟩ := card_eq_two.1 hS2c
    exact ⟨y5, hS2sub (mem_insert_self _ _), y6, hS2sub (mem_insert_of_mem (mem_singleton_self _)), hy56, hPsub2⟩
  have hD6_cases : (D6 F L).card = 2 ∨ (D6 F L).card = 4 ∨ (D6 F L).card = 7 := by omega
  rcases hD6_cases with hD2 | hD4 | hD7
  · -- Geval A: |D6| = 2 → D6 = S6! M0 = ∅, Cg = ∅!
    have hD6eq : D6 F L = S6 F L := (eq_of_subset_of_card_le hS6_sub_D6 (by omega)).symm
    obtain ⟨y5, hy5, y6, hy6, hy56, hPsub⟩ := hex_y56_pi
    obtain ⟨a1, ha1⟩ := hR2_nonempty
    refine build_of_plan y5 y6 hy5 hy6 hy56 ∅ (empty_subset _) (by simp) (by simp)
      ∅ (empty_subset _) (by simp)
      (fun y hy => by
        rcases mem_insert.1 (hPsub hy) with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (mem_singleton.1 h)))
      (fun _ x hx => Or.inl (hD6eq ▸ hx))
      (fun _ => by
        have hEq : (univ \ L).filter (fun x => (∀ N ∈ (∅ : Finset Line), x ∉ N) ∧
            (x ∈ D6 F L → x ∈ S6 F L ∨ x = y5 ∨ x = y6 ∨ ∃ M ∈ (∅ : Finset Line), x ∈ M)) = univ \ L := by
          ext x
          simp only [mem_filter, notMem_empty, IsEmpty.forall_iff, implies_true, true_and, and_iff_left_iff_imp]
          intro _ hxD; exact Or.inl (hD6eq ▸ hxD)
        rw [hEq, card_outside_seven h6]; omega)
      ⟨a1, ha1, fun a ha => ⟨by
        have hra : (thru (Anc F L) a).card = 2 := (mem_filter.1 (mem_of_mem_erase ha)).2
        obtain ⟨N, hN⟩ := card_pos.1 (by omega : 0 < (thru (Anc F L) a).card)
        exact ⟨N, hN, notMem_empty _⟩, fun _ _ h => absurd h (notMem_empty _)⟩, by simp⟩
  · -- Geval B: |D6| = 4 → D6 \ S6 = {d1, d2}, T = Y' \ {d1, d2} is een 3-lijn!
    -- Zet y5 = d1, y6 = d2, M0 = (if T ∈ Out then {T} else ∅), Cg = ∅!
    obtain ⟨T, hTHp, _, hTeq⟩ := d6_card_four_is_triple g h6 hD4
    have hTF : T ∈ F := (mem_filter.1 hTHp).1
    have hD2c : (D6 F L \ S6 F L).card = 2 := by rw [card_sdiff_of_subset hS6_sub_D6, hD4, hs2]
    obtain ⟨d1, d2, hd12, hD2eq⟩ := card_eq_two.1 hD2c
    have hd1 : d1 ∈ Y' := mem_sdiff.2 ⟨(mem_filter.1 (mem_sdiff.1 (hD2eq ▸ mem_insert_self _ _)).1).1,
      (mem_sdiff.1 (hD2eq ▸ mem_insert_self _ _)).2⟩
    have hd2 : d2 ∈ Y' := mem_sdiff.2 ⟨(mem_filter.1 (mem_sdiff.1 (hD2eq ▸ mem_insert_of_mem (mem_singleton_self _))).1).1,
      (mem_sdiff.1 (hD2eq ▸ mem_insert_of_mem (mem_singleton_self _))).2⟩
    have hTsub : T \ L ⊆ Y' \ {d1, d2} := by
      rw [hTeq]; intro z hz
      obtain ⟨hzX, hzD6⟩ := mem_sdiff.1 hz
      refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨hzX, fun h => hzD6 (hS6_sub_D6 h)⟩, ?_⟩
      intro hz12; exact hzD6 (mem_sdiff.1 (hD2eq.symm ▸ hz12)).1
    let M0 : Finset Line := if T ∈ Out F L then {T} else ∅
    have hPi_cov : ∀ y ∈ (Pi F L) \ S6 F L, y = d1 ∨ y = d2 ∨ ∃ M ∈ M0, y ∈ M := by
      intro y hy
      by_cases hyD : y ∈ D6 F L
      · have : y ∈ ({d1, d2} : Finset P) := hD2eq ▸ mem_sdiff.2 ⟨hyD, (mem_sdiff.1 hy).2⟩
        rcases mem_insert.1 this with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (mem_singleton.1 h))
      · right; right
        have hyX : y ∈ univ \ L := (mem_filter.1 (mem_sdiff.1 hy).1).1
        have hyT : y ∈ T \ L := hTeq.symm ▸ mem_sdiff.2 ⟨hyX, hyD⟩
        -- y ∈ T \ L heeft o(y) = 5 (want y ∈ Pi \ S6)!
        have ho5 : o F L y = 5 := by
          obtain ⟨_, a, haL, ha_dem, hneed⟩ := mem_filter.1 (mem_sdiff.1 hy).1
          have hr := hr_le2 a haL
          have hb := outside_budget g (mem_sdiff.1 hyX).2; rw [card_outside_seven h6] at hb
          have hne6 : o F L y ≠ 6 := fun h => (mem_sdiff.1 hy).2 (mem_s6.2 ⟨(mem_sdiff.1 hyX).2, h⟩)
          unfold need at hneed; omega
        -- Elke lijn N ∈ Out F L door y heeft |(N \ L).erase y| ≥ 1, en T heeft |(T \ L).erase y| = 2!
        -- Dus als T ∉ Out F L, dan bedekken de 5 lijnen in Out F L door y minstens 5 punten van X \ (T \ L) = 4 punten, onmogelijk!
        have hT_out : T ∈ Out F L := by
          by_contra hnotO
          have hT3 : (T \ L).card = 3 := by
            rw [hTeq, card_sdiff_of_subset (show D6 F L ⊆ univ \ L from filter_subset _ _), card_outside_seven h6, hD4]
          have hdisj_erase : (thru (Out F L) y : Set Line).PairwiseDisjoint (fun M => M.erase y) := by
            intro A hA B hB hne; rw [Function.onFun, disjoint_left]; intro z hzA hzB
            exact hne (g.eq (mem_filter.1 (mem_thru.1 hA).1).1 (mem_filter.1 (mem_thru.1 hB).1).1
              (ne_of_mem_erase hzA).symm (mem_thru.1 hA).2 (mem_of_mem_erase hzA)
              (mem_thru.1 hB).2 (mem_of_mem_erase hzB))
          have hsub_out : (thru (Out F L) y).biUnion (fun M => M.erase y) ⊆ (univ \ L) \ (T \ L) := by
            intro z hz; obtain ⟨M, hM, hzM⟩ := mem_biUnion.1 hz
            have hMO := (mem_thru.1 hM).1
            refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, disjoint_left.1 (mem_filter.1 hMO).2 (mem_of_mem_erase hzM)⟩, ?_⟩
            intro hzT
            have hMT : M = T := g.eq (mem_filter.1 hMO).1 hTF (ne_of_mem_erase hzM).symm
              (mem_thru.1 hM).2 (mem_of_mem_erase hzM) (mem_sdiff.1 hyT).1 (mem_sdiff.1 hzT).1
            exact hnotO (hMT ▸ hMO)
          have hlow5 : 5 ≤ ((thru (Out F L) y).biUnion (fun M => M.erase y)).card := by
            rw [card_biUnion hdisj_erase]
            have hsum := card_nsmul_le_sum (thru (Out F L) y) (fun M => (M.erase y).card) 1 (fun M hM => by
              have h2 := g.size M (mem_filter.1 (mem_thru.1 hM).1).1
              rw [card_erase_of_mem (mem_thru.1 hM).2]; omega)
            change (thru (Out F L) y).card * 1 ≤ _ at hsum
            unfold o at ho5; omega
          have hup4 : ((univ \ L) \ (T \ L)).card = 4 := by
            rw [card_sdiff_of_subset (by rw [hTeq]; exact sdiff_subset), card_outside_seven h6, hT3]
          have := hlow5.trans (card_le_card hsub_out); omega
        exact ⟨T, by simp [M0, hT_out], (mem_sdiff.1 hyT).1⟩
    obtain ⟨a1, ha1⟩ := hR2_nonempty
    refine build_of_plan d1 d2 hd1 hd2 hd12 M0
      (by
        dsimp [M0]; split_ifs with h
        · exact singleton_subset_iff.2 h
        · exact empty_subset _)
      (fun M hM => by
        dsimp [M0] at hM; split_ifs at hM with h
        · rw [mem_singleton.1 hM]; exact hTsub
        · exact absurd hM (notMem_empty _))
      (fun M hM N hN hne => by
        dsimp [M0] at hM hN; split_ifs at hM hN with h
        · exact absurd ((mem_singleton.1 hM).trans (mem_singleton.1 hN).symm) hne
        · exact absurd hM (notMem_empty _))
      ∅ (empty_subset _) (by simp) hPi_cov
      (fun _ x hx => by
        by_cases hxS : x ∈ S6 F L
        · exact Or.inl hxS
        · have : x ∈ ({d1, d2} : Finset P) := hD2eq ▸ mem_sdiff.2 ⟨hx, hxS⟩
          rcases mem_insert.1 this with rfl | h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl (mem_singleton.1 h))))
      (fun _ => by
        have hEq : (univ \ L).filter (fun x => (∀ N ∈ (∅ : Finset Line), x ∉ N) ∧
            (x ∈ D6 F L → x ∈ S6 F L ∨ x = d1 ∨ x = d2 ∨ ∃ M ∈ M0, x ∈ M)) = univ \ L := by
          ext x; simp only [mem_filter, notMem_empty, IsEmpty.forall_iff, implies_true, true_and, and_iff_left_iff_imp]
          intro _ hxD; by_cases hxS : x ∈ S6 F L
          · exact Or.inl hxS
          · have : x ∈ ({d1, d2} : Finset P) := hD2eq ▸ mem_sdiff.2 ⟨hxD, hxS⟩
            rcases mem_insert.1 this with rfl | h
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl (mem_singleton.1 h)))
        rw [hEq, card_outside_seven h6]; omega)
      ⟨a1, ha1, fun a ha => ⟨by
        have hra : (thru (Anc F L) a).card = 2 := (mem_filter.1 (mem_of_mem_erase ha)).2
        obtain ⟨N, hN⟩ := card_pos.1 (by omega : 0 < (thru (Anc F L) a).card)
        exact ⟨N, hN, notMem_empty _⟩, fun _ _ h => absurd h (notMem_empty _)⟩, by simp⟩
  · -- Geval C: |D6| = 7 (H_X = K₇, H_{Y'} = K₅)!
    have hD6_all : D6 F L = univ \ L := eq_of_subset_of_card_le (filter_subset _ _) (by rw [hD7, card_outside_seven h6])
    -- Elke lijn in HY heeft (M \ L).card = 2, en elk paar {u, v} ⊆ Y' bepaalt een unieke lijn in HY!
    have hpair_HY : ∀ u v : P, u ∈ Y' → v ∈ Y' → u ≠ v →
        ∃ M ∈ HY, M \ L = {u, v} := by
      intro u v hu hv huv
      have huD : u ∈ D6 F L := hD6_all.symm ▸ (mem_sdiff.1 hu).1
      have hvL : v ∉ L := (mem_sdiff.1 (mem_sdiff.1 hv).1).2
      obtain ⟨M, hMF, huM, hvM⟩ := g.complete u v huv
      have hMne : M ≠ L := fun h => (mem_sdiff.1 (mem_sdiff.1 hu).1).2 (h ▸ huM)
      have hge2 : 2 ≤ (M \ L).card := by
        rw [← card_pair huv]; apply card_le_card
        intro z hz; rcases mem_insert.1 hz with rfl | hz
        · exact mem_sdiff.2 ⟨huM, (mem_sdiff.1 (mem_sdiff.1 hu).1).2⟩
        · rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hvM, hvL⟩
      have hMHp : M ∈ Hp F L := mem_filter.2 ⟨hMF, Or.inr hge2⟩
      have h2 := d6_all_pairs g h6 huD hMHp hMne huM
      have hEq : M \ L = {u, v} := (eq_of_subset_of_card_le (fun z hz => by
        rcases mem_insert.1 hz with rfl | hz
        · exact mem_sdiff.2 ⟨huM, (mem_sdiff.1 (mem_sdiff.1 hu).1).2⟩
        · rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hvM, hvL⟩) (by rw [card_pair huv, h2])).symm
      refine ⟨M, mem_filter.2 ⟨hMHp, hMne, by
        rw [hEq]; intro z hz; rcases mem_insert.1 hz with rfl | hz
        · exact hu
        · rw [mem_singleton.1 hz]; exact hv⟩, hEq⟩
    obtain ⟨y5, hy5, y6, hy6, hy56, hPsub⟩ := hex_y56_pi
    let Z : Finset P := Y' \ {y5, y6}
    have hZ3 : Z.card = 3 := by
      have h56sub : ({y5, y6} : Finset P) ⊆ Y' := fun z hz => by
        rcases mem_insert.1 hz with rfl | hz
        · exact hy5
        · rw [mem_singleton.1 hz]; exact hy6
      rw [card_sdiff_of_subset h56sub, hY'5, card_pair hy56]
    have hZ_sub : Z ⊆ Y' := sdiff_subset
    -- Splits op of er een buitenlijn e0 ∈ Out F L bestaat met e0 ⊆ Z:
    by_cases hex_e0 : ∃ e0 ∈ Out F L, e0 \ L ⊆ Z
    · -- Subgeval C1: ∃ e0 ∈ Out(K₅) in Z → M0 = {e0} dekt 6 punten! Alleen z2 ∈ Z \ e0 ontbreekt!
      obtain ⟨e0, he0O, he0sub⟩ := hex_e0
      have he0_HY : e0 ∈ HY := by
        have h2 := two_sdiff g (mem_union_right _ he0O)
        have hne : e0 ≠ L := fun h => by rw [h, sdiff_self] at h2; simp at h2
        exact mem_filter.2 ⟨mem_filter.2 ⟨(mem_filter.1 he0O).1, Or.inr h2⟩, hne, he0sub.trans hZ_sub⟩
      have he0_card2 : (e0 \ L).card = 2 := by
        obtain ⟨u, hu⟩ := card_pos.1 (by have := two_sdiff g (mem_union_right _ he0O); omega : 0 < (e0 \ L).card)
        exact d6_all_pairs g h6 (hD6_all.symm ▸ (mem_sdiff.1 (hZ_sub (he0sub hu))).1)
          (mem_filter.1 he0_HY).1 (mem_filter.1 he0_HY).2.1 (mem_sdiff.1 hu).1
      have hrem1 : (Z \ (e0 \ L)).card = 1 := by rw [card_sdiff_of_subset he0sub, hZ3, he0_card2]
      obtain ⟨z2, hz2Eq⟩ := card_eq_one.1 hrem1
      have hz2Z : z2 ∈ Z := (mem_sdiff.1 (hz2Eq ▸ mem_singleton_self z2)).1
      have hz2Y : z2 ∈ Y' := hZ_sub hz2Z
      have hz2_ne_y5 : z2 ≠ y5 := fun h => (mem_sdiff.1 hz2Z).2 (h ▸ mem_insert_self _ _)
      obtain ⟨eg, hegHY, hegEq⟩ := hpair_HY z2 y5 hz2Y hy5 hz2_ne_y5
      have heg_not_e0 : eg ≠ e0 := fun h =>
        (mem_sdiff.1 (hz2Eq ▸ mem_singleton_self z2)).2 (h ▸ hegEq.symm ▸ mem_insert_self _ _)
      -- Kies a1 ∈ R2: als eg van een a ∈ R2 is, kies a1 = a; anders willekeurige a1 ∈ R2!
      have hex_plan : ∃ a1 ∈ R2,
          (∀ a ∈ R2.erase a1,
            (∃ N1 ∈ thru (Anc F L) a, N1 ∉ ({eg} : Finset Line)) ∧
            (∀ N ∈ thru (Anc F L) a, N ∈ ({eg} : Finset Line) →
              ∀ N' ∈ thru (Anc F L) a, N' ≠ N →
                ∃ p0 ∈ Y'.erase y5, ∃ p1 ∈ Y'.erase y6, p0 ≠ p1 ∧ p0 ∉ N' ∧ p1 ∉ N')) ∧
          (R2.filter (fun a => a ≠ a1 ∧ ∃ N ∈ thru (Anc F L) a, N ∈ ({eg} : Finset Line))).card ≤ 1 := by
        have huniq_anc : ∀ a b : P, a ∈ R2 → b ∈ R2 → eg ∈ thru (Anc F L) a → eg ∈ thru (Anc F L) b → a = b := by
          intro a b ha hb h1 h2; by_contra hne
          have hL' := g.eq (mem_filter.1 (mem_thru.1 h1).1).1 hL hne (mem_thru.1 h1).2 (mem_thru.1 h2).2
            (mem_filter.1 ha).1 (mem_filter.1 hb).1
          exact (mem_filter.1 hegHY).2.1 hL'
        by_cases hhit : ∃ a ∈ R2, eg ∈ thru (Anc F L) a
        · obtain ⟨a1, ha1, ha1eg⟩ := hhit
          refine ⟨a1, ha1, fun a ha => ?_, ?_⟩
          · have hno : eg ∉ thru (Anc F L) a := fun h => (mem_erase.1 ha).1 (huniq_anc a a1 (mem_of_mem_erase ha) ha1 h ha1eg)
            refine ⟨?_, fun N hN hNeg => absurd (mem_singleton.1 hNeg ▸ hN) hno⟩
            have hra : (thru (Anc F L) a).card = 2 := (mem_filter.1 (mem_of_mem_erase ha)).2
            obtain ⟨N, hN⟩ := card_pos.1 (by omega : 0 < (thru (Anc F L) a).card)
            exact ⟨N, hN, fun h => hno (mem_singleton.1 h ▸ hN)⟩
          · have h0 : R2.filter (fun a => a ≠ a1 ∧ ∃ N ∈ thru (Anc F L) a, N ∈ ({eg} : Finset Line)) = ∅ := by
              rw [eq_empty_iff_forall_notMem]; intro a ha
              obtain ⟨haR, hne1, N, hN, hNeg⟩ := mem_filter.1 ha
              exact hne1 (huniq_anc a a1 haR ha1 (mem_singleton.1 hNeg ▸ hN) ha1eg)
            rw [h0]; simp
        · push Not at hhit
          obtain ⟨a1, ha1⟩ := hR2_nonempty
          refine ⟨a1, ha1, fun a ha => ?_, ?_⟩
          · refine ⟨?_, fun N hN hNeg => absurd (mem_singleton.1 hNeg ▸ hN) (hhit a (mem_of_mem_erase ha))⟩
            have hra : (thru (Anc F L) a).card = 2 := (mem_filter.1 (mem_of_mem_erase ha)).2
            obtain ⟨N, hN⟩ := card_pos.1 (by omega : 0 < (thru (Anc F L) a).card)
            exact ⟨N, hN, fun h => hhit a (mem_of_mem_erase ha) (mem_singleton.1 h ▸ hN)⟩
          · have h0 : R2.filter (fun a => a ≠ a1 ∧ ∃ N ∈ thru (Anc F L) a, N ∈ ({eg} : Finset Line)) = ∅ := by
              rw [eq_empty_iff_forall_notMem]; intro a ha
              obtain ⟨haR, _, N, hN, hNeg⟩ := mem_filter.1 ha
              exact hhit a haR (mem_singleton.1 hNeg ▸ hN)
            rw [h0]; simp
      refine build_of_plan y5 y6 hy5 hy6 hy56 {e0} (singleton_subset_iff.2 he0O)
        (fun M hM => by rw [mem_singleton.1 hM]; exact he0sub)
        (fun M hM N hN hne => absurd ((mem_singleton.1 hM).trans (mem_singleton.1 hN).symm) hne)
        {eg} (singleton_subset_iff.2 (mem_sdiff.2 ⟨hegHY, by simp [heg_not_e0]⟩))
        (fun M hM N hN hne => absurd ((mem_singleton.1 hM).trans (mem_singleton.1 hN).symm) hne)
        (fun y hy => by
          rcases mem_insert.1 (hPsub hy) with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (mem_singleton.1 h)))
        (fun _ x hx => by
          have hxX := (mem_filter.1 hx).1
          by_cases hxS : x ∈ S6 F L; · exact Or.inl hxS
          by_cases hx5 : x = y5; · exact Or.inr (Or.inl hx5)
          by_cases hx6 : x = y6; · exact Or.inr (Or.inr (Or.inl hx6))
          have hxZ : x ∈ Z := mem_sdiff.2 ⟨mem_sdiff.2 ⟨hxX, hxS⟩, by simp [hx5, hx6]⟩
          by_cases hxe0 : x ∈ e0 \ L
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e0, mem_singleton_self _, (mem_sdiff.1 hxe0).1⟩)))
          · have hxz2 : x = z2 := mem_singleton.1 (hz2Eq ▸ mem_sdiff.2 ⟨hxZ, hxe0⟩)
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨eg, mem_singleton_self _,
              hxz2 ▸ (mem_sdiff.1 (hegEq.symm ▸ mem_insert_self _ _)).1⟩))))
        (fun _ => by
          -- Alle 5 punten (univ \ L) \ {z2, y5} liggen in het goede filter!
          have hsub : (univ \ L) \ {z2, y5} ⊆ (univ \ L).filter (fun x =>
              (∀ N ∈ ({eg} : Finset Line), x ∉ N) ∧
              (x ∈ D6 F L → x ∈ S6 F L ∨ x = y5 ∨ x = y6 ∨ ∃ M ∈ ({e0} : Finset Line), x ∈ M)) := by
            intro x hx
            obtain ⟨hxX, hxnot⟩ := mem_sdiff.1 hx
            have hxz2 : x ≠ z2 := fun h => hxnot (h ▸ mem_insert_self _ _)
            have hxy5 : x ≠ y5 := fun h => hxnot (h ▸ mem_insert_of_mem (mem_singleton_self _))
            refine mem_filter.2 ⟨hxX, ?_, ?_⟩
            · intro N hN hxN; rw [mem_singleton.1 hN] at hxN
              have : x ∈ ({z2, y5} : Finset P) := hegEq ▸ mem_sdiff.2 ⟨hxN, (mem_sdiff.1 hxX).2⟩
              exact hxnot this
            · intro _
              by_cases hxS : x ∈ S6 F L; · exact Or.inl hxS
              by_cases hx6 : x = y6; · exact Or.inr (Or.inr (Or.inl hx6))
              have hxZ : x ∈ Z := mem_sdiff.2 ⟨mem_sdiff.2 ⟨hxX, hxS⟩, by simp [hxy5, hx6]⟩
              right; right; right; refine ⟨e0, mem_singleton_self _, ?_⟩
              by_contra hnot
              have : x ∈ Z \ (e0 \ L) := mem_sdiff.2 ⟨hxZ, fun h => hnot (mem_sdiff.1 h).1⟩
              exact hxz2 (mem_singleton.1 (hz2Eq ▸ this))
          have h5 : ((univ \ L) \ {z2, y5}).card = 5 := by
            rw [card_sdiff_of_subset (fun z hz => by
              rcases mem_insert.1 hz with rfl | hz
              · exact (mem_sdiff.1 hz2Y).1
              · rw [mem_singleton.1 hz]; exact (mem_sdiff.1 hy5).1),
              card_outside_seven h6, card_pair hz2_ne_y5]
          exact hu_le5.trans (h5 ▸ card_le_card hsub))
        hex_plan
    · -- Subgeval C2: geen buitenlijn in Z → alle 3 randen van driehoek Z zijn verankerd (3 verschillende ankers → u ≤ 3)!
      push Not at hex_e0
      obtain ⟨z0, hz0Z⟩ := card_pos.1 (by omega : 0 < Z.card)
      obtain ⟨z1, z2, hz12, hZrem⟩ := card_eq_two.1 (show (Z.erase z0).card = 2 by rw [card_erase_of_mem hz0Z, hZ3])
      have hz1Z : z1 ∈ Z := mem_of_mem_erase (hZrem ▸ mem_insert_self _ _)
      have hz2Z : z2 ∈ Z := mem_of_mem_erase (hZrem ▸ mem_insert_of_mem (mem_singleton_self _))
      have hz01 : z0 ≠ z1 := (mem_erase.1 (hZrem ▸ mem_insert_self _ _)).1.symm
      have hz02 : z0 ≠ z2 := (mem_erase.1 (hZrem ▸ mem_insert_of_mem (mem_singleton_self _))).1.symm
      have hZeq : Z = {z0, z1, z2} := by rw [← insert_erase hz0Z, hZrem]
      obtain ⟨e01, he01HY, he01Eq⟩ := hpair_HY z0 z1 (hZ_sub hz0Z) (hZ_sub hz1Z) hz01
      obtain ⟨e02, he02HY, he02Eq⟩ := hpair_HY z0 z2 (hZ_sub hz0Z) (hZ_sub hz2Z) hz02
      obtain ⟨e12, he12HY, he12Eq⟩ := hpair_HY z1 z2 (hZ_sub hz1Z) (hZ_sub hz2Z) hz12
      have hZ_anc : ∀ M ∈ HY, M \ L ⊆ Z → M ∈ Anc F L := fun M hM hsub => by
        rcases hp_cases (mem_filter.1 hM).1 with h | hA | hO
        · exact absurd h (mem_filter.1 hM).2.1
        · exact hA
        · exact absurd hsub (hex_e0 M hO)
      have he01A : e01 ∈ Anc F L := hZ_anc e01 he01HY (by
        rw [he01Eq]; intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact hz0Z
        · rw [mem_singleton.1 hz]; exact hz1Z)
      have he02A : e02 ∈ Anc F L := hZ_anc e02 he02HY (by
        rw [he02Eq]; intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact hz0Z
        · rw [mem_singleton.1 hz]; exact hz2Z)
      have he12A : e12 ∈ Anc F L := hZ_anc e12 he12HY (by
        rw [he12Eq]; intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact hz1Z
        · rw [mem_singleton.1 hz]; exact hz2Z)
      -- De 3 ankers van e01, e02, e12 zijn paarsgewijs verschillend (driehoek op Z) → u ≤ 3!
      have get_anc : ∀ M ∈ Anc F L, ∃ a ∈ L, a ∈ M := fun M hMA => by
        obtain ⟨a, haM, haL⟩ := not_disjoint_iff.1 (mem_filter.1 hMA).2.2.1
        exact ⟨a, haL, haM⟩
      obtain ⟨a01, ha01L, ha01M⟩ := get_anc e01 he01A
      obtain ⟨a02, ha02L, ha02M⟩ := get_anc e02 he02A
      obtain ⟨a12, ha12L, ha12M⟩ := get_anc e12 he12A
      have hne_anc : ∀ M N : Line, M ∈ HY → N ∈ HY → M ≠ N → ¬ Disjoint (M \ L) (N \ L) →
          ∀ a b : P, a ∈ L → b ∈ L → a ∈ M → b ∈ N → a ≠ b := by
        intro M N hM hN hMN hnd a b haL _ haM hbN hab; subst hab
        obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.1 hnd
        have hxa : x ≠ a := fun h => (mem_sdiff.1 hx1).2 (h ▸ haL)
        exact hMN (g.eq (mem_filter.1 (mem_filter.1 hM).1).1 (mem_filter.1 (mem_filter.1 hN).1).1 hxa
          (mem_sdiff.1 hx1).1 haM (mem_sdiff.1 hx2).1 hbN)
      have he01_ne_02 : e01 ≠ e02 := fun h => hz12 (by
        have : z1 ∈ ({z0, z2} : Finset P) := he02Eq ▸ h ▸ he01Eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.1 this with h1 | h1
        · exact absurd h1.symm hz01
        · exact mem_singleton.1 h1)
      have he01_ne_12 : e01 ≠ e12 := fun h => hz02 (by
        have : z0 ∈ ({z1, z2} : Finset P) := he12Eq ▸ h ▸ he01Eq.symm ▸ mem_insert_self _ _
        rcases mem_insert.1 this with h1 | h1
        · exact absurd h1 hz01
        · exact mem_singleton.1 h1)
      have he02_ne_12 : e02 ≠ e12 := fun h => hz01 (by
        have : z0 ∈ ({z1, z2} : Finset P) := he12Eq ▸ h ▸ he02Eq.symm ▸ mem_insert_self _ _
        rcases mem_insert.1 this with h1 | h1
        · exact h1
        · exact absurd (mem_singleton.1 h1) hz02)
      have ha_01_02 : a01 ≠ a02 := hne_anc e01 e02 he01HY he02HY he01_ne_02
        (not_disjoint_iff.2 ⟨z0, he01Eq.symm ▸ mem_insert_self _ _, he02Eq.symm ▸ mem_insert_self _ _⟩)
        a01 a02 ha01L ha02L ha01M ha02M
      have ha_01_12 : a01 ≠ a12 := hne_anc e01 e12 he01HY he12HY he01_ne_12
        (not_disjoint_iff.2 ⟨z1, he01Eq.symm ▸ mem_insert_of_mem (mem_singleton_self _), he12Eq.symm ▸ mem_insert_self _ _⟩)
        a01 a12 ha01L ha12L ha01M ha12M
      have ha_02_12 : a02 ≠ a12 := hne_anc e02 e12 he02HY he12HY he02_ne_12
        (not_disjoint_iff.2 ⟨z2, he02Eq.symm ▸ mem_insert_of_mem (mem_singleton_self _), he12Eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
        a02 a12 ha02L ha12L ha02M ha12M
      have hu_le3 : u F L ≤ 3 := by
        have hsub : ({a01, a02, a12} : Finset P) ⊆ L.filter (fun a => 0 < r F L a) := by
          intro a ha
          rcases mem_insert.1 ha with rfl | ha
          · exact mem_filter.2 ⟨ha01L, card_pos.2 ⟨e01, mem_thru.2 ⟨he01A, ha01M⟩⟩⟩
          · rcases mem_insert.1 ha with rfl | ha
            · exact mem_filter.2 ⟨ha02L, card_pos.2 ⟨e02, mem_thru.2 ⟨he02A, ha02M⟩⟩⟩
            · rw [mem_singleton.1 ha]; exact mem_filter.2 ⟨ha12L, card_pos.2 ⟨e12, mem_thru.2 ⟨he12A, ha12M⟩⟩⟩
        have hc3 : ({a01, a02, a12} : Finset P).card = 3 := by
          rw [card_insert_of_notMem (by simp [ha_01_02, ha_01_12]), card_pair ha_02_12]
        have := hc3 ▸ card_le_card hsub
        unfold u; omega
      -- Kies w ∈ {y5, y6} zó dat e2w = {z2, w} niet hetzelfde anker a01 heeft als e01!
      have hz2_ne_y5 : z2 ≠ y5 := fun h => (mem_sdiff.1 hz2Z).2 (h ▸ mem_insert_self _ _)
      have hz2_ne_y6 : z2 ≠ y6 := fun h => (mem_sdiff.1 hz2Z).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
      obtain ⟨e25, he25HY, he25Eq⟩ := hpair_HY z2 y5 (hZ_sub hz2Z) hy5 hz2_ne_y5
      obtain ⟨e26, he26HY, he26Eq⟩ := hpair_HY z2 y6 (hZ_sub hz2Z) hy6 hz2_ne_y6
      have he25_ne_26 : e25 ≠ e26 := fun h => hy56 (by
        have : y5 ∈ ({z2, y6} : Finset P) := he26Eq ▸ h ▸ he25Eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.1 this with h1 | h1
        · exact absurd h1.symm hz2_ne_y5
        · exact mem_singleton.1 h1)
      have hex_w : ∃ w : P, (w = y5 ∨ w = y6) ∧ ∃ ew ∈ HY, ew \ L = {z2, w} ∧ Disjoint e01 ew := by
        -- e25 en e26 snijden elkaar in z2, dus kunnen niet BEIDE a01 bevatten!
        by_cases ha01_25 : a01 ∈ e25
        · refine ⟨y6, Or.inr rfl, e26, he26HY, he26Eq, ?_⟩
          rw [disjoint_left]; intro p hp1 hp2
          by_cases hpL : p ∈ L
          · have hpa : p = a01 := by
              by_contra hne
              exact (mem_filter.1 he01HY).2.1 (g.eq (mem_filter.1 he01A).1 hL hne hp1 ha01M hpL ha01L)
            subst hpa
            have hza : z2 ≠ p := fun h => (mem_sdiff.1 (mem_sdiff.1 (hZ_sub hz2Z)).1).2 (h ▸ hpL)
            exact he25_ne_26 (g.eq (mem_filter.1 (mem_filter.1 he25HY).1).1 (mem_filter.1 (mem_filter.1 he26HY).1).1 hza
              (mem_sdiff.1 (he25Eq.symm ▸ mem_insert_self _ _)).1 ha01_25
              (mem_sdiff.1 (he26Eq.symm ▸ mem_insert_self _ _)).1 hp2)
          · have h1 : p ∈ ({z0, z1} : Finset P) := he01Eq ▸ mem_sdiff.2 ⟨hp1, hpL⟩
            have h2 : p ∈ ({z2, y6} : Finset P) := he26Eq ▸ mem_sdiff.2 ⟨hp2, hpL⟩
            rcases mem_insert.1 h1 with rfl | h1 <;> rcases mem_insert.1 h2 with h2 | h2
            · exact hz02 h2
            · exact (mem_sdiff.1 hz0Z).2 (mem_singleton.1 h2 ▸ mem_insert_of_mem (mem_singleton_self _))
            · exact hz12 ((mem_singleton.1 h1).symm.trans h2)
            · exact (mem_sdiff.1 hz1Z).2 ((mem_singleton.1 h1).symm ▸ mem_singleton.1 h2 ▸ mem_insert_of_mem (mem_singleton_self _))
        · refine ⟨y5, Or.inl rfl, e25, he25HY, he25Eq, ?_⟩
          rw [disjoint_left]; intro p hp1 hp2
          by_cases hpL : p ∈ L
          · have hpa : p = a01 := by
              by_contra hne
              exact (mem_filter.1 he01HY).2.1 (g.eq (mem_filter.1 he01A).1 hL hne hp1 ha01M hpL ha01L)
            exact ha01_25 (hpa ▸ hp2)
          · have h1 : p ∈ ({z0, z1} : Finset P) := he01Eq ▸ mem_sdiff.2 ⟨hp1, hpL⟩
            have h2 : p ∈ ({z2, y5} : Finset P) := he25Eq ▸ mem_sdiff.2 ⟨hp2, hpL⟩
            rcases mem_insert.1 h1 with rfl | h1 <;> rcases mem_insert.1 h2 with h2 | h2
            · exact hz02 h2
            · exact (mem_sdiff.1 hz0Z).2 (mem_singleton.1 h2 ▸ mem_insert_self _ _)
            · exact hz12 ((mem_singleton.1 h1).symm.trans h2)
            · exact (mem_sdiff.1 hz1Z).2 ((mem_singleton.1 h1).symm ▸ mem_singleton.1 h2 ▸ mem_insert_self _ _)
      obtain ⟨w, hw_or, ew, hewHY, hewEq, hdisj_01_w⟩ := hex_w
      have he01_ne_w : e01 ≠ ew := fun h =>
        disjoint_left.1 hdisj_01_w (mem_sdiff.1 (he01Eq.symm ▸ mem_insert_self _ _)).1
          (h ▸ (mem_sdiff.1 (he01Eq.symm ▸ mem_insert_self _ _)).1)
      -- Controleer de R2-planvoorwaarde voor Cg = {e01, ew}!
      have huniq_in : ∀ E ∈ HY, ∀ a b : P, a ∈ R2 → b ∈ R2 → E ∈ thru (Anc F L) a → E ∈ thru (Anc F L) b → a = b := by
        intro E hE a b ha hb h1 h2; by_contra hne
        exact (mem_filter.1 hE).2.1 (g.eq (mem_filter.1 (mem_thru.1 h1).1).1 hL hne
          (mem_thru.1 h1).2 (mem_thru.1 h2).2 (mem_filter.1 ha).1 (mem_filter.1 hb).1)
      -- Als ew van een a2 ∈ R2 is, dan mijdt elke andere lijn N' ∈ thru (Anc) a2 (≠ ew) zowel z2 als w!
      have hew_slot : ∀ a ∈ R2, ew ∈ thru (Anc F L) a → ∀ N' ∈ thru (Anc F L) a, N' ≠ ew →
          ∃ p0 ∈ Y'.erase y5, ∃ p1 ∈ Y'.erase y6, p0 ≠ p1 ∧ p0 ∉ N' ∧ p1 ∉ N' := by
        intro a ha hewa N' hN' hN'ne
        have hdisj_N : Disjoint (ew \ L) (N' \ L) := by
          rw [disjoint_left]; intro p hp1 hp2
          have hpa : p ≠ a := fun h => (mem_sdiff.1 hp1).2 (h ▸ (mem_filter.1 ha).1)
          exact hN'ne.symm (g.eq (mem_filter.1 (mem_thru.1 hewa).1).1 (mem_filter.1 (mem_thru.1 hN').1).1 hpa
            (mem_sdiff.1 hp1).1 (mem_thru.1 hewa).2 (mem_sdiff.1 hp2).1 (mem_thru.1 hN').2)
        have hz2_not : z2 ∉ N' := fun h => disjoint_left.1 hdisj_N
          (hewEq.symm ▸ mem_insert_self _ _) (mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_sdiff.1 (hZ_sub hz2Z)).1).2⟩)
        have hw_not : w ∉ N' := fun h => disjoint_left.1 hdisj_N
          (hewEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
          (mem_sdiff.2 ⟨h, by
            rcases hw_or with hw5 | hw6
            · exact hw5 ▸ (mem_sdiff.1 (mem_sdiff.1 hy5).1).2
            · exact hw6 ▸ (mem_sdiff.1 (mem_sdiff.1 hy6).1).2⟩)
        rcases hw_or with hw5 | hw6
        · rw [hw5] at hw_not
          exact ⟨z2, mem_erase.2 ⟨hz2_ne_y5, hZ_sub hz2Z⟩, y5, mem_erase.2 ⟨hy56, hy5⟩, hz2_ne_y5, hz2_not, hw_not⟩
        · rw [hw6] at hw_not
          exact ⟨y6, mem_erase.2 ⟨hy56.symm, hy6⟩, z2, mem_erase.2 ⟨hz2_ne_y6, hZ_sub hz2Z⟩, hz2_ne_y6.symm, hw_not, hz2_not⟩
      have hex_plan : ∃ a1 ∈ R2,
          (∀ a ∈ R2.erase a1,
            (∃ N1 ∈ thru (Anc F L) a, N1 ∉ ({e01, ew} : Finset Line)) ∧
            (∀ N ∈ thru (Anc F L) a, N ∈ ({e01, ew} : Finset Line) →
              ∀ N' ∈ thru (Anc F L) a, N' ≠ N →
                ∃ p0 ∈ Y'.erase y5, ∃ p1 ∈ Y'.erase y6, p0 ≠ p1 ∧ p0 ∉ N' ∧ p1 ∉ N')) ∧
          (R2.filter (fun a => a ≠ a1 ∧ ∃ N ∈ thru (Anc F L) a, N ∈ ({e01, ew} : Finset Line))).card ≤ 1 := by
        have hnot_both_same : ∀ a ∈ R2, ¬ (e01 ∈ thru (Anc F L) a ∧ ew ∈ thru (Anc F L) a) := fun a _ ⟨h1, h2⟩ =>
          disjoint_left.1 hdisj_01_w (mem_thru.1 h1).2 (mem_thru.1 h2).2
        have hex_notCg : ∀ a ∈ R2, ∃ N1 ∈ thru (Anc F L) a, N1 ∉ ({e01, ew} : Finset Line) := fun a ha => by
          obtain ⟨A, B, hAB, hTa⟩ := card_eq_two.1 (mem_filter.1 ha).2
          have hA : A ∈ thru (Anc F L) a := hTa ▸ mem_insert_self _ _
          have hB : B ∈ thru (Anc F L) a := hTa ▸ mem_insert_of_mem (mem_singleton_self _)
          by_cases hACg : A ∈ ({e01, ew} : Finset Line)
          · refine ⟨B, hB, fun hBCg => ?_⟩
            rcases mem_insert.1 hACg with rfl | hACg <;> rcases mem_insert.1 hBCg with hB' | hB'
            · exact hAB hB'.symm
            · exact hnot_both_same a ha ⟨hA, mem_singleton.1 hB' ▸ hB⟩
            · exact hnot_both_same a ha ⟨hB' ▸ hB, mem_singleton.1 hACg ▸ hA⟩
            · exact hAB ((mem_singleton.1 hACg).trans (mem_singleton.1 hB').symm)
          · exact ⟨A, hA, hACg⟩
        by_cases h01R2 : a01 ∈ R2
        · refine ⟨a01, h01R2, fun a ha => ⟨hex_notCg a (mem_of_mem_erase ha), fun N hN hNCg N' hN' hN'ne => ?_⟩, ?_⟩
          · rcases mem_insert.1 hNCg with hN1 | hNCg
            · exact absurd (huniq_in e01 he01HY a a01 (mem_of_mem_erase ha) h01R2 (hN1 ▸ hN) (mem_thru.2 ⟨he01A, ha01M⟩))
                (mem_erase.1 ha).1
            · rw [mem_singleton.1 hNCg] at hN hN'ne
              exact hew_slot a (mem_of_mem_erase ha) hN N' hN' hN'ne
          · apply card_le_one.2; intro a ha b hb
            obtain ⟨haR, hane, Na, hNa, hNaCg⟩ := mem_filter.1 ha
            obtain ⟨hbR, hbne, Nb, hNb, hNbCg⟩ := mem_filter.1 hb
            have hNa_ew : Na = ew := by
              rcases mem_insert.1 hNaCg with h1 | h
              · exact absurd (huniq_in e01 he01HY a a01 haR h01R2 (h1 ▸ hNa) (mem_thru.2 ⟨he01A, ha01M⟩)) hane
              · exact mem_singleton.1 h
            have hNb_ew : Nb = ew := by
              rcases mem_insert.1 hNbCg with h1 | h
              · exact absurd (huniq_in e01 he01HY b a01 hbR h01R2 (h1 ▸ hNb) (mem_thru.2 ⟨he01A, ha01M⟩)) hbne
              · exact mem_singleton.1 h
            exact huniq_in ew hewHY a b haR hbR (hNa_ew ▸ hNa) (hNb_ew ▸ hNb)
        · -- e01 zit niet in R2! Als ew in R2 zit, kies a1 = anker van ew; anders willekeurige a1 ∈ R2!
          have hno01 : ∀ a ∈ R2, e01 ∉ thru (Anc F L) a := fun a ha h =>
            h01R2 (by
              have hEq : a = a01 := by
                by_contra hne
                exact (mem_filter.1 he01HY).2.1 (g.eq (mem_filter.1 he01A).1 hL hne
                  (mem_thru.1 h).2 ha01M (mem_filter.1 ha).1 ha01L)
              exact hEq ▸ ha)
          by_cases hwR2 : ∃ a ∈ R2, ew ∈ thru (Anc F L) a
          · obtain ⟨a1, ha1, ha1ew⟩ := hwR2
            refine ⟨a1, ha1, fun a ha => ⟨hex_notCg a (mem_of_mem_erase ha), fun N hN hNCg _ _ _ => ?_⟩, ?_⟩
            · rcases mem_insert.1 hNCg with rfl | h
              · exact absurd hN (hno01 a (mem_of_mem_erase ha))
              · exact absurd (huniq_in ew hewHY a a1 (mem_of_mem_erase ha) ha1 (mem_singleton.1 h ▸ hN) ha1ew) (mem_erase.1 ha).1
            · have h0 : R2.filter (fun a => a ≠ a1 ∧ ∃ N ∈ thru (Anc F L) a, N ∈ ({e01, ew} : Finset Line)) = ∅ := by
                rw [eq_empty_iff_forall_notMem]; intro a ha
                obtain ⟨haR, hne1, N, hN, hNCg⟩ := mem_filter.1 ha
                rcases mem_insert.1 hNCg with rfl | h
                · exact hno01 a haR hN
                · exact hne1 (huniq_in ew hewHY a a1 haR ha1 (mem_singleton.1 h ▸ hN) ha1ew)
              rw [h0]; simp
          · push Not at hwR2
            obtain ⟨a1, ha1⟩ := hR2_nonempty
            refine ⟨a1, ha1, fun a ha => ⟨hex_notCg a (mem_of_mem_erase ha), fun N hN hNCg _ _ _ => ?_⟩, ?_⟩
            · rcases mem_insert.1 hNCg with rfl | h
              · exact absurd hN (hno01 a (mem_of_mem_erase ha))
              · exact absurd (mem_singleton.1 h ▸ hN) (hwR2 a (mem_of_mem_erase ha))
            · have h0 : R2.filter (fun a => a ≠ a1 ∧ ∃ N ∈ thru (Anc F L) a, N ∈ ({e01, ew} : Finset Line)) = ∅ := by
                rw [eq_empty_iff_forall_notMem]; intro a ha
                obtain ⟨haR, _, N, hN, hNCg⟩ := mem_filter.1 ha
                rcases mem_insert.1 hNCg with rfl | h
                · exact hno01 a haR hN
                · exact hwR2 a haR (mem_singleton.1 h ▸ hN)
              rw [h0]; simp
      refine build_of_plan y5 y6 hy5 hy6 hy56 ∅ (empty_subset _) (by simp) (by simp)
        {e01, ew} (by
          intro M hM; rcases mem_insert.1 hM with rfl | hM
          · exact mem_sdiff.2 ⟨he01HY, notMem_empty _⟩
          · rw [mem_singleton.1 hM]; exact mem_sdiff.2 ⟨hewHY, notMem_empty _⟩)
        (fun M hM N hN hne => by
          rcases mem_insert.1 hM with rfl | hM <;> rcases mem_insert.1 hN with hN | hN
          · exact absurd hN.symm hne
          · rw [mem_singleton.1 hN]; exact hdisj_01_w
          · rw [mem_singleton.1 hM, hN]; exact hdisj_01_w.symm
          · exact absurd ((mem_singleton.1 hM).trans (mem_singleton.1 hN).symm) hne)
        (fun y hy => by
          rcases mem_insert.1 (hPsub hy) with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (mem_singleton.1 h)))
        (fun _ x hx => by
          have hxX := (mem_filter.1 hx).1
          by_cases hxS : x ∈ S6 F L; · exact Or.inl hxS
          by_cases hx5 : x = y5; · exact Or.inr (Or.inl hx5)
          by_cases hx6 : x = y6; · exact Or.inr (Or.inr (Or.inl hx6))
          have hxZ : x ∈ Z := mem_sdiff.2 ⟨mem_sdiff.2 ⟨hxX, hxS⟩, by simp [hx5, hx6]⟩
          rw [hZeq] at hxZ
          right; right; right; right
          rcases mem_insert.1 hxZ with rfl | hxZ
          · exact ⟨e01, mem_insert_self _ _, (mem_sdiff.1 (he01Eq.symm ▸ mem_insert_self _ _)).1⟩
          · rcases mem_insert.1 hxZ with rfl | hxZ
            · exact ⟨e01, mem_insert_self _ _, (mem_sdiff.1 (he01Eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
            · rw [mem_singleton.1 hxZ]
              exact ⟨ew, mem_insert_of_mem (mem_singleton_self _), (mem_sdiff.1 (hewEq.symm ▸ mem_insert_self _ _)).1⟩)
        (fun _ => by
          -- De 3 punten {s0, s1, (if w = y5 then y6 else y5)} mijden Cg = {e01, ew} en zien kleur 0!
          let w' : P := if w = y5 then y6 else y5
          have hw'Y : w' ∈ Y' := by dsimp [w']; split_ifs <;> assumption
          have hw'ne_w : w' ≠ w := by
            rcases hw_or with rfl | rfl
            · simp [w', hy56.symm]
            · simp [w', hy56.symm, hy56]
          have hsub : ({s0, s1, w'} : Finset P) ⊆ (univ \ L).filter (fun x =>
              (∀ N ∈ ({e01, ew} : Finset Line), x ∉ N) ∧
              (x ∈ D6 F L → x ∈ S6 F L ∨ x = y5 ∨ x = y6 ∨ ∃ M ∈ (∅ : Finset Line), x ∈ M)) := by
            intro x hx
            have hxX : x ∈ univ \ L := by
              rcases mem_insert.1 hx with rfl | hx
              · exact (filter_subset _ _) hs0
              · rcases mem_insert.1 hx with rfl | hx
                · exact (filter_subset _ _) hs1
                · rw [mem_singleton.1 hx]; exact (mem_sdiff.1 hw'Y).1
            refine mem_filter.2 ⟨hxX, ?_, ?_⟩
            · intro N hN hxN
              have hxML : x ∈ N \ L := mem_sdiff.2 ⟨hxN, (mem_sdiff.1 hxX).2⟩
              rcases mem_insert.1 hN with rfl | hN
              · rw [he01Eq] at hxML
                have hxZ : x ∈ Z := by
                  rcases mem_insert.1 hxML with h | h
                  · exact h ▸ hz0Z
                  · exact (mem_singleton.1 h) ▸ hz1Z
                rcases mem_insert.1 hx with rfl | hx
                · exact hs0_not_Y' (hZ_sub hxZ)
                · rcases mem_insert.1 hx with rfl | hx
                  · exact hs1_not_Y' (hZ_sub hxZ)
                  · rw [mem_singleton.1 hx] at hxZ; dsimp [w'] at hxZ; split_ifs at hxZ
                    · exact (mem_sdiff.1 hxZ).2 (mem_insert_of_mem (mem_singleton_self _))
                    · exact (mem_sdiff.1 hxZ).2 (mem_insert_self _ _)
              · rw [mem_singleton.1 hN, hewEq] at hxML
                rcases mem_insert.1 hx with rfl | hx
                · rcases mem_insert.1 hxML with h1 | h1
                  · exact hs0_not_Y' (h1 ▸ hZ_sub hz2Z)
                  · rw [mem_singleton.1 h1] at hs0_not_Y'
                    rcases hw_or with rfl | rfl <;> [exact hs0_not_Y' hy5; exact hs0_not_Y' hy6]
                · rcases mem_insert.1 hx with rfl | hx
                  · rcases mem_insert.1 hxML with h1 | h1
                    · exact hs1_not_Y' (h1 ▸ hZ_sub hz2Z)
                    · rw [mem_singleton.1 h1] at hs1_not_Y'
                      rcases hw_or with rfl | rfl <;> [exact hs1_not_Y' hy5; exact hs1_not_Y' hy6]
                  · rw [mem_singleton.1 hx] at hxML
                    rcases mem_insert.1 hxML with h1 | h1
                    · rw [h1] at hw'ne_w; dsimp [w'] at h1; split_ifs at h1
                      · exact (mem_sdiff.1 hz2Z).2 (h1 ▸ mem_insert_of_mem (mem_singleton_self _))
                      · exact (mem_sdiff.1 hz2Z).2 (h1 ▸ mem_insert_self _ _)
                    · exact hw'ne_w (mem_singleton.1 h1)
            · intro _
              rcases mem_insert.1 hx with rfl | hx
              · exact Or.inl hs0
              · rcases mem_insert.1 hx with rfl | hx
                · exact Or.inl hs1
                · rw [mem_singleton.1 hx]; dsimp [w']; split_ifs
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inl rfl)
          have h3 : ({s0, s1, w'} : Finset P).card = 3 := by
            have hs0w : s0 ≠ w' := fun h => hs0_not_Y' (h ▸ hw'Y)
            have hs1w : s1 ≠ w' := fun h => hs1_not_Y' (h ▸ hw'Y)
            rw [card_insert_of_notMem (by simp [hs01, hs0w]), card_pair hs1w]
          exact hu_le3.trans (h3 ▸ card_le_card hsub))
        hex_plan

/-! ## 5. Gecombineerde export voor heel `|S₆| ≥ 2` -/

/-- **Hoofdstelling voor Tak I (`|S₆| ≥ 2`):** elke lineaire ruimte `F` op 13 punten met een
6-lijn `L ∈ F` en minstens twee buitenpunten van buitengraad 6 is 13-kleurbaar. -/
theorem s6_ge2_colorable {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hge2 : 2 ≤ (S6 F L).card) :
    EFL13Completion.Colorable F := by
  by_cases hK : K F L = 0
  · exact k0_colorable g hL h6 hK
  · have hKpos : 0 < K F L := by
      have hge0 : 0 ≤ K F L := sum_nonneg fun _ _ => le_max_left _ _
      omega
    have hlt4 : (S6 F L).card < 4 := by
      by_contra hge4; exact hK (k_eq_zero_of_s6_ge4 g h6 (by omega))
    by_cases h2 : (S6 F L).card = 2
    · exact s6_eq2_colorable g hL h6 hKpos h2
    · exact s6_eq3_colorable g hL h6 hKpos (by omega)

end EFL13Rank6
