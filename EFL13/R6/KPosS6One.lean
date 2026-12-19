module
public import EFL13.R6.K6OneFact
@[expose] public section

/-!
# Tak I (deel 2): `|S₆| = 1` volledig gesloten via `LL.assemble6` (`KPosS6One`)

Antigravity — Gemini 4 Neon (Extra High), 9 december 2026. Privé en lokaal.

Bewijst onvoorwaardelijk voor elke lineaire ruimte `F` op 13 punten met 6-lijn `L ∈ F` en
uniek graad-6 buitenpunt `S6 F L = {x0}`:
`s6_eq1_colorable : EFL13Completion.Colorable F`.

Structuur van het bewijs (100% zuiver meetkundig, nul zoekwerk):
1. `s6_eq1_piY_card_le_four`: `|PiY| ≤ 4` voor `PiY = {y ∈ Y | o(y) = 5 ∧ ∃ a ∈ R2, {a, y} ∈ F}`.
2. `s6_eq1_exists_m0_for_y0`: voor elke `y0 ∈ Y` en elke `S ⊆ Y.erase y0` met `|S| ≤ 3` en
   `∀ p ∈ S, o(p) = 5` bestaat een matching `M0 ⊆ OutY` die `y0` mijdt en `S` dekt.
3. `s6_eq1_copy_plan_le5` (cykeltruc voor `k + r2 ≤ 5`, `k ≤ 4`): wijst aan elk `a ∈ R3` twee
   kopielijnen en aan elk `b ∈ R2` één kopielijn op kleuren `{1..5}` toe met uniforme graadgrens
   `deg_{Ccp}(z) ≤ 4` op `Y.erase y0`, plus optionele vermijding van een rand in `C_free` bij `k=2, r2=3`.
4. `s6_eq1_copy_plan_eq6` (`k + r2 = 6`, `u = 0`, `k ≤ 3`): gesloten paarconstructie voor `k=0,1,2,3`.
5. `build_s6_eq1`: assembleert `0` op `L, {x0, y0}, M0`, `1..5` op `{x0, c}` en `Ccp`, `6..11` op
   `HY \ (M0 ∪ Ccp ∪ Cg)` via `hp_sub_r2_six_colorable`, en `12` op `Cg`, via 4-klassen-properness.
6. `s6_eq1_colorable`: sluit `u = 6` (`K = 0`), `u = 0`, `|R3| = 5` (`k6_onefact_colorable`), en
   voor `1 ≤ u ≤ 5` alle 5 waarden `|D6Y| ∈ {0, 1, 2, 3, 6}` (waarbij `K₆` zonder buiten-2-matching
   direct naar `k6_onefact_colorable` gaat).
-/

namespace EFL13Rank6
open Finset LL EFL13C9Census EFL13K0Census EFL13C1Census

/-! ## 1. Basiseigenschappen van `HY`, `OutY`, `R3`, `R2` en `PiY` bij `S6 F L = {x0}` -/

private theorem s6_eq1_r_le3 {F : Finset Line} {L : Line} (g : Space F) (h6 : L.card = 6)
    {x0 : P} (hS6eq : S6 F L = {x0}) {a : P} (ha : a ∈ L) : r F L a ≤ 3 := by
  have := r_le_of_s6_card g h6 ha
  rw [hS6eq, card_singleton] at this; omega

private theorem s6_eq1_anc_sub_Y {F : Finset Line} {L : Line} (g : Space F) (h6 : L.card = 6)
    {x0 : P} (hx0S : x0 ∈ S6 F L) {M : Line} (hMA : M ∈ Anc F L) :
    M \ L ⊆ (univ \ L).erase x0 := fun _ hz =>
  mem_erase.2 ⟨fun h => s6_not_mem_anc g h6 hx0S hMA (h ▸ (mem_sdiff.1 hz).1),
    mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩⟩

private theorem s6_eq1_anc_in_HY {F : Finset Line} {L : Line} (g : Space F) (h6 : L.card = 6)
    {x0 : P} (hx0S : x0 ∈ S6 F L) {M : Line} (hMA : M ∈ Anc F L) :
    M ∈ (Hp F L).filter (fun N => N ≠ L ∧ N \ L ⊆ (univ \ L).erase x0) := by
  have h2 := two_sdiff g (mem_union_left _ hMA)
  exact mem_filter.2 ⟨mem_filter.2 ⟨(mem_filter.1 hMA).1, Or.inr h2⟩,
    fun h => by rw [h, sdiff_self] at h2; simp at h2, s6_eq1_anc_sub_Y g h6 hx0S hMA⟩

private theorem s6_eq1_r3_partition {F : Finset Line} {L : Line} (g : Space F) (h6 : L.card = 6)
    {x0 : P} (hx0S : x0 ∈ S6 F L) {a : P} (haL : a ∈ L) (hra3 : r F L a = 3) :
    (thru (Anc F L) a).biUnion (fun M => M \ L) = (univ \ L).erase x0 ∧
    (∀ M ∈ thru (Anc F L) a, (M \ L).card = 2) ∧
    (thru (Anc F L) a : Set Line).PairwiseDisjoint (fun M => M \ L) := by
  let Y := (univ \ L).erase x0
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem ((filter_subset _ _) hx0S), card_outside_seven h6]
  have hpd : (thru (Anc F L) a : Set Line).PairwiseDisjoint (fun M => M \ L) := by
    intro M hM N hN hne; rw [Function.onFun, disjoint_left]; intro z hzM hzN
    have hza : z ≠ a := fun h => (mem_sdiff.1 hzM).2 (h ▸ haL)
    exact hne (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1 hza
      (mem_sdiff.1 hzM).1 (mem_thru.1 hM).2 (mem_sdiff.1 hzN).1 (mem_thru.1 hN).2)
  have hsub : (thru (Anc F L) a).biUnion (fun M => M \ L) ⊆ Y := fun z hz => by
    obtain ⟨M, hMa, hzM⟩ := mem_biUnion.1 hz
    exact s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 hMa).1 hzM
  have hlow : 6 ≤ ((thru (Anc F L) a).biUnion (fun M => M \ L)).card := by
    rw [card_biUnion hpd]
    have hsum := card_nsmul_le_sum (thru (Anc F L) a) (fun M => (M \ L).card) 2
      (fun M hM => two_sdiff g (mem_union_left _ (mem_thru.1 hM).1))
    unfold r at hra3; change (thru (Anc F L) a).card * 2 ≤ _ at hsum; omega
  have hEqY : (thru (Anc F L) a).biUnion (fun M => M \ L) = Y :=
    eq_of_subset_of_card_le hsub (by omega)
  have hcard2 : ∀ M ∈ thru (Anc F L) a, (M \ L).card = 2 := fun M hMa => by
    have hge2 := two_sdiff g (mem_union_left _ (mem_thru.1 hMa).1)
    by_contra hne
    have hge3 : 3 ≤ (M \ L).card := by omega
    have hsum : 7 ≤ ∑ N ∈ thru (Anc F L) a, (N \ L).card := by
      rw [← add_sum_erase _ _ hMa]
      have hrest := card_nsmul_le_sum ((thru (Anc F L) a).erase M) (fun N => (N \ L).card) 2
        (fun N hN => two_sdiff g (mem_union_left _ (mem_thru.1 (mem_of_mem_erase hN)).1))
      change ((thru (Anc F L) a).erase M).card * 2 ≤ _ at hrest
      rw [card_erase_of_mem hMa] at hrest; unfold r at hra3; omega
    have h6c := congrArg Finset.card hEqY; rw [card_biUnion hpd, hY6] at h6c; omega
  exact ⟨hEqY, hcard2, hpd⟩

private theorem s6_eq1_anc_card_le15 {F : Finset Line} {L : Line} (g : Space F) (h6 : L.card = 6)
    {x0 : P} (hx0S : x0 ∈ S6 F L) :
    ∑ M ∈ Anc F L, (M \ L).card.choose 2 ≤ 15 := by
  let Y := (univ \ L).erase x0
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem ((filter_subset _ _) hx0S), card_outside_seven h6]
  have hpd : (Anc F L : Set Line).PairwiseDisjoint (fun M => (M \ L).powersetCard 2) := by
    intro M hM N hN hne; rw [Function.onFun, disjoint_left]; intro e heM heN
    obtain ⟨hsubM, hc2⟩ := mem_powersetCard.1 heM
    obtain ⟨hsubN, _⟩ := mem_powersetCard.1 heN
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hc2
    exact hne (g.eq (mem_filter.1 hM).1 (mem_filter.1 hN).1 huv
      (mem_sdiff.1 (hsubM (mem_insert_self _ _))).1 (mem_sdiff.1 (hsubM (mem_insert_of_mem (mem_singleton_self _)))).1
      (mem_sdiff.1 (hsubN (mem_insert_self _ _))).1 (mem_sdiff.1 (hsubN (mem_insert_of_mem (mem_singleton_self _)))).1)
  have hsub : (Anc F L).biUnion (fun M => (M \ L).powersetCard 2) ⊆ Y.powersetCard 2 := by
    intro e he; obtain ⟨M, hM, heM⟩ := mem_biUnion.1 he
    obtain ⟨hs, hc⟩ := mem_powersetCard.1 heM
    exact mem_powersetCard.2 ⟨hs.trans (s6_eq1_anc_sub_Y g h6 hx0S hM), hc⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hpd, card_powersetCard, hY6] at hcard
  have hcongr : ∑ M ∈ Anc F L, ((M \ L).powersetCard 2).card = ∑ M ∈ Anc F L, (M \ L).card.choose 2 :=
    sum_congr rfl fun M _ => card_powersetCard 2 (M \ L)
  rw [hcongr] at hcard; exact hcard

private theorem s6_eq1_sum_r_eq_anc {F : Finset Line} {L : Line} (g : Space F) (hL : L ∈ F) :
    ∑ a ∈ L, r F L a = (Anc F L).card := by
  have hpd : (L : Set P).PairwiseDisjoint (fun a => thru (Anc F L) a) := by
    intro a ha b hb hab; rw [Function.onFun, disjoint_left]; intro M hMa hMb
    exact (mem_filter.1 (mem_thru.1 hMa).1).2.1
      (g.eq (mem_filter.1 (mem_thru.1 hMa).1).1 hL hab (mem_thru.1 hMa).2 (mem_thru.1 hMb).2 ha hb)
  have hEq : L.biUnion (fun a => thru (Anc F L) a) = Anc F L := by
    ext M; simp only [mem_biUnion, mem_thru]; constructor
    · rintro ⟨_, _, hMA, _⟩; exact hMA
    · intro hMA; obtain ⟨a, haM, haL⟩ := not_disjoint_iff.1 (mem_filter.1 hMA).2.2.1
      exact ⟨a, haL, hMA, haM⟩
  have := congrArg Finset.card hEq; rw [card_biUnion hpd] at this; exact this

private theorem s6_eq1_piY_card_le_four {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {x0 : P} (hx0S : x0 ∈ S6 F L) :
    let Y := (univ \ L).erase x0
    let R2 := L.filter (fun a => r F L a = 2)
    (Y.filter (fun y => o F L y = 5 ∧ ∃ a ∈ R2, ({a, y} : Line) ∈ F)).card ≤ 4 := by
  classical
  let Y := (univ \ L).erase x0
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem ((filter_subset _ _) hx0S), card_outside_seven h6]
  let R2 := L.filter (fun a => r F L a = 2)
  let PiY := Y.filter (fun y => o F L y = 5 ∧ ∃ a ∈ R2, ({a, y} : Line) ∈ F)
  have hmiss_le2 : ∀ a ∈ R2, (Y.filter (fun y => ({a, y} : Line) ∈ F)).card ≤ 2 := fun a ha => by
    have haL := (mem_filter.1 ha).1; have hra2 := (mem_filter.1 ha).2
    have hpd : (thru (Anc F L) a : Set Line).PairwiseDisjoint (fun M => M \ L) := by
      intro M hM N hN hne; rw [Function.onFun, disjoint_left]; intro z hzM hzN
      have hza : z ≠ a := fun h => (mem_sdiff.1 hzM).2 (h ▸ haL)
      exact hne (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1 hza
        (mem_sdiff.1 hzM).1 (mem_thru.1 hM).2 (mem_sdiff.1 hzN).1 (mem_thru.1 hN).2)
    let covA := (thru (Anc F L) a).biUnion (fun M => M \ L)
    have hcov_sub : covA ⊆ Y := fun z hz => by
      obtain ⟨M, hMa, hzM⟩ := mem_biUnion.1 hz; exact s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 hMa).1 hzM
    have hcov_ge4 : 4 ≤ covA.card := by
      rw [card_biUnion hpd]
      have hsum := card_nsmul_le_sum (thru (Anc F L) a) (fun M => (M \ L).card) 2
        (fun M hM => two_sdiff g (mem_union_left _ (mem_thru.1 hM).1))
      unfold r at hra2; change (thru (Anc F L) a).card * 2 ≤ _ at hsum; omega
    have hsub : Y.filter (fun y => ({a, y} : Line) ∈ F) ⊆ Y \ covA := fun y hy => by
      obtain ⟨hyY, hayF⟩ := mem_filter.1 hy
      refine mem_sdiff.2 ⟨hyY, fun h => ?_⟩
      obtain ⟨M, hMa, hyM⟩ := mem_biUnion.1 h
      exact not_pair g (mem_thru.1 hMa).1 haL (mem_sdiff.1 (mem_of_mem_erase hyY)).2 (mem_thru.1 hMa).2 (mem_sdiff.1 hyM).1 hayF
    have := (card_le_card hsub).trans (by rw [card_sdiff_of_subset hcov_sub, hY6]; omega : (Y \ covA).card ≤ 2)
    exact this
  change PiY.card ≤ 4
  by_cases hR2_0 : R2.card = 0
  · have hE : PiY = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro y hy
      obtain ⟨_, _, a, ha, _⟩ := mem_filter.1 hy; exact absurd (card_pos.2 ⟨a, ha⟩) (by omega)
    rw [hE, card_empty]; omega
  by_cases hR2_le2 : R2.card ≤ 2
  · have hsub : PiY ⊆ R2.biUnion (fun a => Y.filter (fun y => ({a, y} : Line) ∈ F)) := fun y hy => by
      obtain ⟨hyY, _, a, ha, hayF⟩ := mem_filter.1 hy
      exact mem_biUnion.2 ⟨a, ha, mem_filter.2 ⟨hyY, hayF⟩⟩
    have hcard := (card_le_card hsub).trans card_biUnion_le
    have hsum : ∑ a ∈ R2, (Y.filter (fun y => ({a, y} : Line) ∈ F)).card ≤ ∑ _a ∈ R2, 2 := sum_le_sum hmiss_le2
    rw [sum_const] at hsum; change _ ≤ R2.card * 2 at hsum; omega
  · -- R2.card ≥ 3 ⇒ ∑_{y ∈ Y} deg_Anc(y) ≥ 2 * |Anc| ≥ 4 * R2.card ≥ 12, onmogelijk bij |PiY| ≥ 5 (max 5*1 + 5 = 10)!
    by_contra hgt; have hge5 : 5 ≤ PiY.card := by omega
    have hanc_ge6 : 6 ≤ (Anc F L).card := by
      have hsr := s6_eq1_sum_r_eq_anc g hL
      have hge : ∑ a ∈ R2, r F L a ≤ ∑ a ∈ L, r F L a := sum_le_sum_of_subset (filter_subset _ _)
      have h2r : ∑ a ∈ R2, r F L a = 2 * R2.card := by
        have hc : ∑ a ∈ R2, r F L a = ∑ _a ∈ R2, 2 := sum_congr rfl fun a ha => (mem_filter.1 ha).2
        rw [hc, sum_const]; change R2.card * 2 = _; omega
      omega
    have hdeg_sum_ge12 : 12 ≤ ∑ y ∈ Y, (thru (Anc F L) y).card := by
      have hswap : ∑ y ∈ Y, (thru (Anc F L) y).card = ∑ M ∈ Anc F L, (M \ L).card := by
        have h1 : ∀ y ∈ Y, (thru (Anc F L) y).card = ∑ M ∈ Anc F L, if y ∈ M \ L then 1 else 0 := fun y hy => by
          rw [card_eq_sum_ones, ← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
          ext M; simp only [thru, mem_filter, mem_sdiff]
          exact ⟨fun ⟨hMA, hyM⟩ => ⟨hMA, hyM, (mem_sdiff.1 (mem_of_mem_erase hy)).2⟩, fun ⟨hMA, hyM, _⟩ => ⟨hMA, hyM⟩⟩
        rw [sum_congr rfl h1, sum_comm]
        refine sum_congr rfl fun M hM => ?_
        rw [← sum_filter, sum_const]
        have hEqf : Y.filter (fun y => y ∈ M \ L) = M \ L := by
          ext y; simp only [mem_filter]; exact ⟨fun h => h.2, fun hy => ⟨s6_eq1_anc_sub_Y g h6 hx0S hM hy, hy⟩⟩
        rw [hEqf]; change (M \ L).card * 1 = (M \ L).card; omega
      rw [hswap]
      have hlow := card_nsmul_le_sum (Anc F L) (fun M => (M \ L).card) 2 (fun M hM => two_sdiff g (mem_union_left _ hM))
      change (Anc F L).card * 2 ≤ _ at hlow; omega
    have hdeg_le1 : ∀ y ∈ PiY, (thru (Anc F L) y).card ≤ 1 := fun y hy => by
      obtain ⟨hyY, ho5, _⟩ := mem_filter.1 hy
      have hb := outside_budget g (mem_sdiff.1 (mem_of_mem_erase hyY)).2
      rw [card_outside_seven h6] at hb; omega
    have hdeg_le5 : ∀ y ∈ Y, (thru (Anc F L) y).card ≤ 5 := fun y hy => by
      have hpd : (thru (Anc F L) y : Set Line).PairwiseDisjoint (fun M => (M \ L).erase y) := by
        intro M hM N hN hne; rw [Function.onFun, disjoint_left]; intro z hzM hzN
        exact hne (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1 (ne_of_mem_erase hzM).symm
          (mem_thru.1 hM).2 (mem_sdiff.1 (mem_of_mem_erase hzM)).1 (mem_thru.1 hN).2 (mem_sdiff.1 (mem_of_mem_erase hzN)).1)
      have hsub : (thru (Anc F L) y).biUnion (fun M => (M \ L).erase y) ⊆ Y.erase y := fun z hz => by
        obtain ⟨M, hM, hzM⟩ := mem_biUnion.1 hz
        exact mem_erase.2 ⟨ne_of_mem_erase hzM, s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 hM).1 (mem_of_mem_erase hzM)⟩
      have hlow : (thru (Anc F L) y).card ≤ ((thru (Anc F L) y).biUnion (fun M => (M \ L).erase y)).card := by
        rw [card_biUnion hpd]
        have hsum := card_nsmul_le_sum (thru (Anc F L) y) (fun M => ((M \ L).erase y).card) 1 fun M hM => by
          have h2 := two_sdiff g (mem_union_left _ (mem_thru.1 hM).1)
          rw [card_erase_of_mem (mem_sdiff.2 ⟨(mem_thru.1 hM).2, (mem_sdiff.1 (mem_of_mem_erase hy)).2⟩)]; omega
        change (thru (Anc F L) y).card * 1 ≤ _ at hsum; omega
      have := hlow.trans (card_le_card hsub); rw [card_erase_of_mem hy, hY6] at this; omega
    have hsplit : ∑ y ∈ Y, (thru (Anc F L) y).card =
        ∑ y ∈ PiY, (thru (Anc F L) y).card + ∑ y ∈ Y \ PiY, (thru (Anc F L) y).card := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (filter_subset _ _)]
    have h1 : ∑ y ∈ PiY, (thru (Anc F L) y).card ≤ PiY.card := by
      have := sum_le_sum hdeg_le1; rw [sum_const] at this; simpa using this
    have h2 : ∑ y ∈ Y \ PiY, (thru (Anc F L) y).card ≤ 5 * (Y \ PiY).card := by
      have := sum_le_sum (s := Y \ PiY) fun y hy => hdeg_le5 y (mem_sdiff.1 hy).1
      rw [sum_const] at this; change _ ≤ (Y \ PiY).card * 5 at this; omega
    have hc : (Y \ PiY).card = 6 - PiY.card := by rw [card_sdiff_of_subset (filter_subset _ _), hY6]
    have hle6 : PiY.card ≤ 6 := (card_le_card (filter_subset _ _)).trans_eq hY6
    omega

/-! ## 2. Buiten-matching `M0` voor elke `(y0, S)` met `|S| ≤ 3` en `∀ p ∈ S, o(p) = 5` -/

private theorem s6_eq1_o5_props {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {x0 : P} (hx0S : x0 ∈ S6 F L) {p : P}
    (hpY : p ∈ (univ \ L).erase x0) (ho5 : o F L p = 5) :
    let Y := (univ \ L).erase x0
    let OutY := (Out F L).filter (fun M => M \ L ⊆ Y)
    (thru OutY p).card = 4 ∧
    (thru (Anc F L) p).card ≤ 1 ∧
    (∀ M ∈ thru OutY p, (M \ L).card ≤ 3) ∧
    (∀ M ∈ thru OutY p, (M \ L).card = 3 →
      ∀ q ∈ Y \ (M \ L), ({p, q} : Line) ∈ OutY) ∧
    (∀ M ∈ thru (Anc F L) p, (M \ L).card = 2 ∧
      ∀ q ∈ Y \ (M \ L), ({p, q} : Line) ∈ OutY) := by
  classical
  let Y := (univ \ L).erase x0
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem ((filter_subset _ _) hx0S), card_outside_seven h6]
  let OutY := (Out F L).filter (fun M => M \ L ⊆ Y)
  have hpL : p ∉ L := (mem_sdiff.1 (mem_of_mem_erase hpY)).2
  have hpx0 : p ≠ x0 := ne_of_mem_erase hpY
  have hpair0 : ({x0, p} : Line) ∈ thru (Out F L) p :=
    mem_thru.2 ⟨s6_pair_out g hL h6 hx0S hpL hpx0.symm, mem_insert_of_mem (mem_singleton_self _)⟩
  have hOutEq : thru OutY p = (thru (Out F L) p).erase {x0, p} := by
    ext M; simp only [thru, OutY, mem_filter, mem_erase]; constructor
    · rintro ⟨⟨hMO, hsub⟩, hpM⟩
      exact ⟨fun h => ne_of_mem_erase (hsub (mem_sdiff.2 ⟨h ▸ mem_insert_self _ _, (mem_s6.1 hx0S).1⟩)) rfl, hMO, hpM⟩
    · rintro ⟨hne, hMO, hpM⟩
      refine ⟨⟨hMO, fun z hz => mem_erase.2 ⟨fun hzx => hne (g.eq (mem_filter.1 hMO).1 (mem_filter.1 (mem_thru.1 hpair0).1).1 hpx0.symm
        (hzx ▸ (mem_sdiff.1 hz).1) hpM (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))),
        mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩⟩⟩, hpM⟩
  have hOut4 : (thru OutY p).card = 4 := by
    have hpos : 0 < (thru (Out F L) p).card := card_pos.2 ⟨_, hpair0⟩
    rw [hOutEq, card_erase_of_mem hpair0]; unfold o at ho5; omega
  have hAnc1 : (thru (Anc F L) p).card ≤ 1 := by
    have hb := outside_budget g hpL; rw [card_outside_seven h6] at hb; omega
  have hpdO : (thru OutY p : Set Line).PairwiseDisjoint (fun M => (M \ L).erase p) := by
    intro M hM N hN hne; rw [Function.onFun, disjoint_left]; intro z hzM hzN
    exact hne (g.eq (mem_filter.1 (mem_filter.1 (mem_thru.1 hM).1).1).1
      (mem_filter.1 (mem_filter.1 (mem_thru.1 hN).1).1).1 (ne_of_mem_erase hzM).symm
      (mem_thru.1 hM).2 (mem_sdiff.1 (mem_of_mem_erase hzM)).1 (mem_thru.1 hN).2 (mem_sdiff.1 (mem_of_mem_erase hzN)).1)
  have hsubO : (thru OutY p).biUnion (fun M => (M \ L).erase p) ⊆ Y.erase p := fun z hz => by
    obtain ⟨M, hM, hzM⟩ := mem_biUnion.1 hz
    exact mem_erase.2 ⟨ne_of_mem_erase hzM, (mem_filter.1 (mem_thru.1 hM).1).2 (mem_of_mem_erase hzM)⟩
  have hge1O : ∀ M ∈ thru OutY p, 1 ≤ ((M \ L).erase p).card := fun M hM => by
    have h2 := two_sdiff g (mem_union_right _ (mem_filter.1 (mem_thru.1 hM).1).1)
    rw [card_erase_of_mem (mem_sdiff.2 ⟨(mem_thru.1 hM).2, hpL⟩)]; omega
  have hle3 : ∀ M ∈ thru OutY p, (M \ L).card ≤ 3 := fun M hM => by
    by_contra hgt
    have hge3 : 3 ≤ ((M \ L).erase p).card := by
      rw [card_erase_of_mem (mem_sdiff.2 ⟨(mem_thru.1 hM).2, hpL⟩)]; omega
    have hsum : 6 ≤ ∑ N ∈ thru OutY p, ((N \ L).erase p).card := by
      rw [← add_sum_erase _ _ hM]
      have hrest := card_nsmul_le_sum ((thru OutY p).erase M) (fun N => ((N \ L).erase p).card) 1
        (fun N hN => hge1O N (mem_of_mem_erase hN))
      change ((thru OutY p).erase M).card * 1 ≤ _ at hrest; rw [card_erase_of_mem hM, hOut4] at hrest; omega
    have hle5 := card_le_card hsubO; rw [card_biUnion hpdO, card_erase_of_mem hpY, hY6] at hle5; omega
  have h3_other2 : ∀ M ∈ thru OutY p, (M \ L).card = 3 → ∀ q ∈ Y \ (M \ L), ({p, q} : Line) ∈ OutY := by
    intro M hM hM3 q hq
    have hM2 : ((M \ L).erase p).card = 2 := by rw [card_erase_of_mem (mem_sdiff.2 ⟨(mem_thru.1 hM).2, hpL⟩), hM3]
    have hsum_ge5 : 5 ≤ ((thru OutY p).biUnion (fun N => (N \ L).erase p)).card := by
      rw [card_biUnion hpdO, ← add_sum_erase _ _ hM, hM2]
      have hrest := card_nsmul_le_sum ((thru OutY p).erase M) (fun N => ((N \ L).erase p).card) 1
        (fun N hN => hge1O N (mem_of_mem_erase hN))
      change ((thru OutY p).erase M).card * 1 ≤ _ at hrest; rw [card_erase_of_mem hM, hOut4] at hrest; omega
    have hEq5 : (thru OutY p).biUnion (fun N => (N \ L).erase p) = Y.erase p :=
      eq_of_subset_of_card_le hsubO (by rw [card_erase_of_mem hpY, hY6]; omega)
    have hqp : q ≠ p := fun h => (mem_sdiff.1 hq).2 (h ▸ mem_sdiff.2 ⟨(mem_thru.1 hM).2, hpL⟩)
    obtain ⟨N, hN, hqN⟩ := mem_biUnion.1 (hEq5.symm ▸ mem_erase.2 ⟨hqp, (mem_sdiff.1 hq).1⟩)
    have hNM : N ≠ M := fun h => (mem_sdiff.1 hq).2 (h ▸ mem_of_mem_erase hqN)
    have hN1 : ((N \ L).erase p).card = 1 := by
      by_contra hne
      have hge2 : 2 ≤ ((N \ L).erase p).card := by have := hge1O N hN; omega
      have hsum6 : 6 ≤ ∑ K ∈ thru OutY p, ((K \ L).erase p).card := by
        rw [← add_sum_erase _ _ hM, ← add_sum_erase _ _ (mem_erase.2 ⟨hNM, hN⟩)]
        have hrest := card_nsmul_le_sum (((thru OutY p).erase M).erase N) (fun K => ((K \ L).erase p).card) 1
          (fun K hK => hge1O K (mem_of_mem_erase (mem_of_mem_erase hK)))
        change (((thru OutY p).erase M).erase N).card * 1 ≤ _ at hrest
        rw [card_erase_of_mem (mem_erase.2 ⟨hNM, hN⟩), card_erase_of_mem hM, hOut4] at hrest; omega
      have h5c := congrArg Finset.card hEq5; rw [card_biUnion hpdO, card_erase_of_mem hpY, hY6] at h5c; omega
    have hNeq1 : (N \ L).erase p = {q} := (eq_of_subset_of_card_le (singleton_subset_iff.2 hqN) (by rw [card_singleton, hN1])).symm
    have hNpair : N = {p, q} := by
      have hNL : N \ L = N := out_sdiff (mem_filter.1 (mem_thru.1 hN).1).1
      rw [← hNL, ← insert_erase (mem_sdiff.2 ⟨(mem_thru.1 hN).2, hpL⟩), hNeq1]
    exact hNpair ▸ (mem_thru.1 hN).1
  have hAnc_props : ∀ M ∈ thru (Anc F L) p, (M \ L).card = 2 ∧ ∀ q ∈ Y \ (M \ L), ({p, q} : Line) ∈ OutY := by
    intro M hMa
    have hAnc_eq1 : (thru (Anc F L) p).card = 1 := by
      have hpos : 0 < (thru (Anc F L) p).card := card_pos.2 ⟨M, hMa⟩; omega
    have hpD6 : p ∈ D6 F L := mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hpL⟩, by rw [hAnc_eq1, ho5]⟩
    have hM2 : (M \ L).card = 2 := d6_all_pairs g h6 hpD6 (mem_filter.1 (s6_eq1_anc_in_HY g h6 hx0S (mem_thru.1 hMa).1)).1
      (mem_filter.1 (mem_thru.1 hMa).1).2.1 (mem_thru.1 hMa).2
    refine ⟨hM2, fun q hq => ?_⟩
    have hqp : q ≠ p := fun h => (mem_sdiff.1 hq).2 (h ▸ mem_sdiff.2 ⟨(mem_thru.1 hMa).2, hpL⟩)
    obtain ⟨N, hNH, hNL, hNeq⟩ := d6_pair_line g h6 hpD6 (mem_sdiff.1 (mem_of_mem_erase (mem_sdiff.1 hq).1)).2 hqp.symm
    have hNO : N ∈ Out F L := by
      rcases hp_cases hNH with rfl | hA | hO
      · exact absurd rfl hNL
      · exfalso
        have hNM : N = M := card_le_one.1 hAnc1 N (mem_thru.2 ⟨hA, (mem_sdiff.1 (hNeq.symm ▸ mem_insert_self _ _)).1⟩) M hMa
        exact (mem_sdiff.1 hq).2 (hNM ▸ hNeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      · exact hO
    have hNpair : N = {p, q} := by rw [← out_sdiff hNO, hNeq]
    exact mem_filter.2 ⟨hNpair ▸ hNO, by
      rw [← hNpair, hNeq]; intro z hz; rcases mem_insert.1 hz with rfl | hz; exact hpY; rw [mem_singleton.1 hz]; exact (mem_sdiff.1 hq).1⟩
  exact ⟨hOut4, hAnc1, hle3, h3_other2, hAnc_props⟩

private theorem s6_eq1_exists_m0_for_y0 {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {x0 : P} (hx0S : x0 ∈ S6 F L)
    (y0 : P) (hy0Y : y0 ∈ (univ \ L).erase x0)
    (S : Finset P) (hSsub : S ⊆ ((univ \ L).erase x0).erase y0)
    (hScard : S.card ≤ 3) (hSo5 : ∀ p ∈ S, o F L p = 5) :
    let Y := (univ \ L).erase x0
    let OutY := (Out F L).filter (fun M => M \ L ⊆ Y)
    ∃ M0 : Finset Line, M0 ⊆ OutY ∧
      (∀ M ∈ M0, y0 ∉ M) ∧
      (∀ A ∈ M0, ∀ B ∈ M0, A ≠ B → Disjoint A B) ∧
      (∀ p ∈ S, ∃ M ∈ M0, p ∈ M) := by
  classical
  let Y := (univ \ L).erase x0
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem ((filter_subset _ _) hx0S), card_outside_seven h6]
  let OutY := (Out F L).filter (fun M => M \ L ⊆ Y)
  have hOut_avoid3 : ∀ p ∈ S, ∀ a b c : P, a ≠ p → b ≠ p → c ≠ p →
      ∃ E ∈ OutY, p ∈ E ∧ a ∉ E ∧ b ∉ E ∧ c ∉ E := by
    intro p hp a b c hap hbp hcp
    obtain ⟨hO4, _, _, _, _⟩ := s6_eq1_o5_props g hL h6 hx0S (mem_of_mem_erase (hSsub hp)) (hSo5 p hp)
    change (thru OutY p).card = 4 at hO4
    let hit (x : P) := (thru OutY p).filter (fun E => x ∈ E)
    have hhit1 : ∀ x : P, x ≠ p → (hit x).card ≤ 1 := fun x hxp => by
      apply card_le_one.2; intro E1 h1 E2 h2
      exact g.eq (mem_filter.1 (mem_filter.1 (mem_thru.1 (mem_filter.1 h1).1).1).1).1
        (mem_filter.1 (mem_filter.1 (mem_thru.1 (mem_filter.1 h2).1).1).1).1 hxp
        (mem_filter.1 h1).2 (mem_thru.1 (mem_filter.1 h1).1).2
        (mem_filter.1 h2).2 (mem_thru.1 (mem_filter.1 h2).1).2
    have hbad_le3 : (hit a ∪ hit b ∪ hit c).card ≤ 3 :=
      (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (hhit1 a hap) (hhit1 b hbp))) (hhit1 c hcp))
    have hgood : (thru OutY p \ (hit a ∪ hit b ∪ hit c)).Nonempty :=
      card_pos.1 (by have := card_sdiff_add_card_inter (thru OutY p) (hit a ∪ hit b ∪ hit c)
                     have := card_le_card (inter_subset_right (s₁ := thru OutY p) (s₂ := hit a ∪ hit b ∪ hit c)); omega)
    obtain ⟨E, hE⟩ := hgood
    obtain ⟨hEp, hnot⟩ := mem_sdiff.1 hE
    refine ⟨E, (mem_thru.1 hEp).1, (mem_thru.1 hEp).2,
      fun haE => hnot (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hEp, haE⟩))),
      fun hbE => hnot (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hEp, hbE⟩))),
      fun hcE => hnot (mem_union_right _ (mem_filter.2 ⟨hEp, hcE⟩))⟩
  have hline_HY : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ∃ E ∈ Hp F L, E ≠ L ∧ E \ L ⊆ Y ∧ u ∈ E ∧ v ∈ E := by
    intro u hu v hv huv
    obtain ⟨E, hEF, huE, hvE⟩ := g.complete u v huv
    have hEneL : E ≠ L := fun h => (mem_sdiff.1 (mem_of_mem_erase hu)).2 (h ▸ huE)
    have hE2 : 2 ≤ (E \ L).card := by
      rw [← card_pair huv]; apply card_le_card; intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact mem_sdiff.2 ⟨huE, (mem_sdiff.1 (mem_of_mem_erase hu)).2⟩
      · rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hvE, (mem_sdiff.1 (mem_of_mem_erase hv)).2⟩
    have hEHp : E ∈ Hp F L := mem_filter.2 ⟨hEF, Or.inr hE2⟩
    have hx0not : x0 ∉ E := fun hxE => by
      obtain ⟨w, _, hEw⟩ := s6_line_eq_pair g hL h6 hx0S hEHp hxE
      have huw : u ∈ ({x0, w} : Finset P) := hEw ▸ huE
      have hvw : v ∈ ({x0, w} : Finset P) := hEw ▸ hvE
      rcases mem_insert.1 huw with h1 | h1; exact ne_of_mem_erase hu h1
      rcases mem_insert.1 hvw with h2 | h2; exact ne_of_mem_erase hv h2
      exact huv ((mem_singleton.1 h1).trans (mem_singleton.1 h2).symm)
    exact ⟨E, hEHp, hEneL, fun z hz => mem_erase.2 ⟨fun h => hx0not (h ▸ (mem_sdiff.1 hz).1), mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩⟩, huE, hvE⟩
  have hpair_disj2 : ∀ (E1 E2 : Line), E1 ∈ OutY → E2 ∈ OutY → y0 ∉ E1 → y0 ∉ E2 → Disjoint E1 E2 →
      (∀ p ∈ S, p ∈ E1 ∨ p ∈ E2) →
      ∃ M0 : Finset Line, M0 ⊆ OutY ∧ (∀ M ∈ M0, y0 ∉ M) ∧
        (∀ A ∈ M0, ∀ B ∈ M0, A ≠ B → Disjoint A B) ∧ (∀ p ∈ S, ∃ M ∈ M0, p ∈ M) := by
    intro E1 E2 h1 h2 hy1 hy2 hd hcov
    refine ⟨{E1, E2}, fun M hM => by rcases mem_insert.1 hM with rfl | hM; exact h1; rw [mem_singleton.1 hM]; exact h2,
      fun M hM => by rcases mem_insert.1 hM with rfl | hM; exact hy1; rw [mem_singleton.1 hM]; exact hy2,
      fun A hA B hB hne => by
        rcases mem_insert.1 hA with hA' | hA' <;> rcases mem_insert.1 hB with hB' | hB'
        · exact absurd (hA'.trans hB'.symm) hne
        · rw [hA', mem_singleton.1 hB']; exact hd
        · rw [mem_singleton.1 hA', hB']; exact hd.symm
        · exact absurd ((mem_singleton.1 hA').trans (mem_singleton.1 hB').symm) hne,
      fun p hp => by rcases hcov p hp with h | h; exact ⟨E1, mem_insert_self _ _, h⟩; exact ⟨E2, mem_insert_of_mem (mem_singleton_self _), h⟩⟩
  have hsing : ∀ (E : Line), E ∈ OutY → y0 ∉ E → (∀ p ∈ S, p ∈ E) →
      ∃ M0 : Finset Line, M0 ⊆ OutY ∧ (∀ M ∈ M0, y0 ∉ M) ∧
        (∀ A ∈ M0, ∀ B ∈ M0, A ≠ B → Disjoint A B) ∧ (∀ p ∈ S, ∃ M ∈ M0, p ∈ M) := fun E hE hyE hcov =>
    ⟨{E}, singleton_subset_iff.2 hE, fun M hM => (mem_singleton.1 hM) ▸ hyE,
      fun A hA B hB hne => absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne,
      fun p hp => ⟨E, mem_singleton_self _, hcov p hp⟩⟩
  by_cases hS0 : S.card = 0
  · exact ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _),
      fun p hp => absurd (card_pos.2 ⟨p, hp⟩) (by omega)⟩
  by_cases hS1 : S.card = 1
  · obtain ⟨p1, hp1Eq⟩ := card_eq_one.1 hS1
    have hp1S : p1 ∈ S := hp1Eq ▸ mem_singleton_self p1
    obtain ⟨E, hEO, hp1E, hy0E, _, _⟩ := hOut_avoid3 p1 hp1S y0 y0 y0 (ne_of_mem_erase (hSsub hp1S)).symm (ne_of_mem_erase (hSsub hp1S)).symm (ne_of_mem_erase (hSsub hp1S)).symm
    exact hsing E hEO hy0E (fun p hp => (mem_singleton.1 (hp1Eq ▸ hp)) ▸ hp1E)
  by_cases hS2 : S.card = 2
  · obtain ⟨p1, p2, hp12, hSEq⟩ := card_eq_two.1 hS2
    have hp1S : p1 ∈ S := hSEq ▸ mem_insert_self _ _
    have hp2S : p2 ∈ S := hSEq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hp1Y : p1 ∈ Y := mem_of_mem_erase (hSsub hp1S)
    have hp2Y : p2 ∈ Y := mem_of_mem_erase (hSsub hp2S)
    obtain ⟨E, hEHp, hEneL, hEsubY, hp1E, hp2E⟩ := hline_HY p1 hp1Y p2 hp2Y hp12
    by_cases hgoodE : E ∈ Out F L ∧ y0 ∉ E
    · exact hsing E (mem_filter.2 ⟨hgoodE.1, hEsubY⟩) hgoodE.2 (fun p hp => by
        rcases mem_insert.1 (hSEq ▸ hp) with rfl | h; exact hp1E; rw [mem_singleton.1 h]; exact hp2E)
    · -- E ∈ Anc OF y0 ∈ E: in beide gevallen hebben p1 en p2 2-lijnen in OutY naar elk punt van R3 = Y \ {y0, p1, p2}!
      let R3 := ((Y.erase y0).erase p1).erase p2
      have hR3c : R3.card = 3 := by
        rw [card_erase_of_mem (mem_erase.2 ⟨hp12.symm, hSsub hp2S⟩), card_erase_of_mem (hSsub hp1S), card_erase_of_mem hy0Y, hY6]
      obtain ⟨q1, hq1, q2, hq2, hq12⟩ := one_lt_card.1 (by omega : 1 < R3.card)
      have hq1_notE : q1 ∉ E \ L := fun hq1E => by
        have hq1L : q1 ∉ L := (mem_sdiff.1 hq1E).2
        have hq1p1 : q1 ≠ p1 := ne_of_mem_erase (mem_of_mem_erase hq1)
        have hq1p2 : q1 ≠ p2 := ne_of_mem_erase hq1
        have hq1y0 : q1 ≠ y0 := ne_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hq1))
        rcases hp_cases hEHp with rfl | hA | hO
        · exact hEneL rfl
        · obtain ⟨_, _, _, _, hAp⟩ := s6_eq1_o5_props g hL h6 hx0S hp1Y (hSo5 p1 hp1S)
          have h2 := (hAp E (mem_thru.2 ⟨hA, hp1E⟩)).1
          have h3 : ({p1, p2, q1} : Finset P) ⊆ E \ L := fun z hz => by
            rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hp1E, (mem_sdiff.1 (mem_of_mem_erase hp1Y)).2⟩
            rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hp2E, (mem_sdiff.1 (mem_of_mem_erase hp2Y)).2⟩
            rw [mem_singleton.1 hz]; exact hq1E
          have hc3 : ({p1, p2, q1} : Finset P).card = 3 := by rw [card_insert_of_notMem (by simp [hp12, hq1p1.symm]), card_pair hq1p2.symm]
          have := hc3 ▸ card_le_card h3; omega
        · have hy0E : y0 ∈ E := by by_contra h; exact hgoodE ⟨hO, h⟩
          obtain ⟨_, _, hle3, _, _⟩ := s6_eq1_o5_props g hL h6 hx0S hp1Y (hSo5 p1 hp1S)
          have hE3 := hle3 E (mem_thru.2 ⟨mem_filter.2 ⟨hO, hEsubY⟩, hp1E⟩)
          have h4 : ({y0, p1, p2, q1} : Finset P) ⊆ E \ L := fun z hz => by
            rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hy0E, (mem_sdiff.1 (mem_of_mem_erase hy0Y)).2⟩
            rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hp1E, (mem_sdiff.1 (mem_of_mem_erase hp1Y)).2⟩
            rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hp2E, (mem_sdiff.1 (mem_of_mem_erase hp2Y)).2⟩
            rw [mem_singleton.1 hz]; exact hq1E
          have hc4 : ({y0, p1, p2, q1} : Finset P).card = 4 := by
            rw [card_insert_of_notMem (by simp [(ne_of_mem_erase (hSsub hp1S)).symm, (ne_of_mem_erase (hSsub hp2S)).symm, hq1y0.symm]),
                card_insert_of_notMem (by simp [hp12, hq1p1.symm]), card_pair hq1p2.symm]
          have := hc4 ▸ card_le_card h4; omega
      have hq2_notE : q2 ∉ E \ L := fun hq2E => by
        have hq2p1 : q2 ≠ p1 := ne_of_mem_erase (mem_of_mem_erase hq2)
        have hq2p2 : q2 ≠ p2 := ne_of_mem_erase hq2
        have hq2y0 : q2 ≠ y0 := ne_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hq2))
        rcases hp_cases hEHp with rfl | hA | hO
        · exact hEneL rfl
        · obtain ⟨_, _, _, _, hAp⟩ := s6_eq1_o5_props g hL h6 hx0S hp1Y (hSo5 p1 hp1S)
          have h2 := (hAp E (mem_thru.2 ⟨hA, hp1E⟩)).1
          have h3 : ({p1, p2, q2} : Finset P) ⊆ E \ L := fun z hz => by
            rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hp1E, (mem_sdiff.1 (mem_of_mem_erase hp1Y)).2⟩
            rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hp2E, (mem_sdiff.1 (mem_of_mem_erase hp2Y)).2⟩
            rw [mem_singleton.1 hz]; exact hq2E
          have hc3 : ({p1, p2, q2} : Finset P).card = 3 := by rw [card_insert_of_notMem (by simp [hp12, hq2p1.symm]), card_pair hq2p2.symm]
          have := hc3 ▸ card_le_card h3; omega
        · have hy0E : y0 ∈ E := by by_contra h; exact hgoodE ⟨hO, h⟩
          obtain ⟨_, _, hle3, _, _⟩ := s6_eq1_o5_props g hL h6 hx0S hp1Y (hSo5 p1 hp1S)
          have hE3 := hle3 E (mem_thru.2 ⟨mem_filter.2 ⟨hO, hEsubY⟩, hp1E⟩)
          have h4 : ({y0, p1, p2, q2} : Finset P) ⊆ E \ L := fun z hz => by
            rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hy0E, (mem_sdiff.1 (mem_of_mem_erase hy0Y)).2⟩
            rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hp1E, (mem_sdiff.1 (mem_of_mem_erase hp1Y)).2⟩
            rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hp2E, (mem_sdiff.1 (mem_of_mem_erase hp2Y)).2⟩
            rw [mem_singleton.1 hz]; exact hq2E
          have hc4 : ({y0, p1, p2, q2} : Finset P).card = 4 := by
            rw [card_insert_of_notMem (by simp [(ne_of_mem_erase (hSsub hp1S)).symm, (ne_of_mem_erase (hSsub hp2S)).symm, hq2y0.symm]),
                card_insert_of_notMem (by simp [hp12, hq2p1.symm]), card_pair hq2p2.symm]
          have := hc4 ▸ card_le_card h4; omega
      have h1O : ({p1, q1} : Line) ∈ OutY := by
        obtain ⟨_, _, hle3, h3o, hAp⟩ := s6_eq1_o5_props g hL h6 hx0S hp1Y (hSo5 p1 hp1S)
        rcases hp_cases hEHp with rfl | hA | hO
        · exact absurd rfl hEneL
        · exact (hAp E (mem_thru.2 ⟨hA, hp1E⟩)).2 q1 (mem_sdiff.2 ⟨mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hq1)), hq1_notE⟩)
        · have hy0E : y0 ∈ E := by by_contra h; exact hgoodE ⟨hO, h⟩
          have h3ge : 3 ≤ (E \ L).card := by
            have hsub3 : ({y0, p1, p2} : Finset P) ⊆ E \ L := fun z hz => by
              rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hy0E, (mem_sdiff.1 (mem_of_mem_erase hy0Y)).2⟩
              rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hp1E, (mem_sdiff.1 (mem_of_mem_erase hp1Y)).2⟩
              rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hp2E, (mem_sdiff.1 (mem_of_mem_erase hp2Y)).2⟩
            have hc3 : ({y0, p1, p2} : Finset P).card = 3 := by
              rw [card_insert_of_notMem (by simp [(ne_of_mem_erase (hSsub hp1S)).symm, (ne_of_mem_erase (hSsub hp2S)).symm]), card_pair hp12]
            exact hc3 ▸ card_le_card hsub3
          have hE3 : (E \ L).card = 3 := le_antisymm (hle3 E (mem_thru.2 ⟨mem_filter.2 ⟨hO, hEsubY⟩, hp1E⟩)) h3ge
          exact h3o E (mem_thru.2 ⟨mem_filter.2 ⟨hO, hEsubY⟩, hp1E⟩) hE3 q1
            (mem_sdiff.2 ⟨mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hq1)), hq1_notE⟩)
      have h2O : ({p2, q2} : Line) ∈ OutY := by
        obtain ⟨_, _, hle3, h3o, hAp⟩ := s6_eq1_o5_props g hL h6 hx0S hp2Y (hSo5 p2 hp2S)
        rcases hp_cases hEHp with rfl | hA | hO
        · exact absurd rfl hEneL
        · exact (hAp E (mem_thru.2 ⟨hA, hp2E⟩)).2 q2 (mem_sdiff.2 ⟨mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hq2)), hq2_notE⟩)
        · have hy0E : y0 ∈ E := by by_contra h; exact hgoodE ⟨hO, h⟩
          have h3ge : 3 ≤ (E \ L).card := by
            have hsub3 : ({y0, p1, p2} : Finset P) ⊆ E \ L := fun z hz => by
              rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hy0E, (mem_sdiff.1 (mem_of_mem_erase hy0Y)).2⟩
              rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hp1E, (mem_sdiff.1 (mem_of_mem_erase hp1Y)).2⟩
              rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hp2E, (mem_sdiff.1 (mem_of_mem_erase hp2Y)).2⟩
            have hc3 : ({y0, p1, p2} : Finset P).card = 3 := by
              rw [card_insert_of_notMem (by simp [(ne_of_mem_erase (hSsub hp1S)).symm, (ne_of_mem_erase (hSsub hp2S)).symm]), card_pair hp12]
            exact hc3 ▸ card_le_card hsub3
          have hE3 : (E \ L).card = 3 := le_antisymm (hle3 E (mem_thru.2 ⟨mem_filter.2 ⟨hO, hEsubY⟩, hp2E⟩)) h3ge
          exact h3o E (mem_thru.2 ⟨mem_filter.2 ⟨hO, hEsubY⟩, hp2E⟩) hE3 q2
            (mem_sdiff.2 ⟨mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hq2)), hq2_notE⟩)
      refine hpair_disj2 {p1, q1} {p2, q2} h1O h2O
        (by simp [(ne_of_mem_erase (hSsub hp1S)).symm, (ne_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hq1))).symm])
        (by simp [(ne_of_mem_erase (hSsub hp2S)).symm, (ne_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hq2))).symm])
        (by rw [disjoint_left]; intro z h1 h2
            rcases mem_insert.1 h1 with rfl | h1 <;> rcases mem_insert.1 h2 with rfl | h2
            · exact hp12 rfl
            · exact ne_of_mem_erase (mem_of_mem_erase hq2) (mem_singleton.1 h2).symm
            · exact ne_of_mem_erase hq1 (mem_singleton.1 h1).symm
            · exact hq12 ((mem_singleton.1 h1).symm.trans (mem_singleton.1 h2)))
        (fun p hp => by rcases mem_insert.1 (hSEq ▸ hp) with rfl | h; exact Or.inl (mem_insert_self _ _)
                        rw [mem_singleton.1 h]; exact Or.inr (mem_insert_self _ _))
  · -- S.card = 3: minstens één paar {a, b} ⊆ S heeft line(a, b) ∈ OutY met y0 ∉ line(a, b)!
    have hS3 : S.card = 3 := by omega
    obtain ⟨a, haS, b, hbS, hab⟩ := one_lt_card.1 (by omega : 1 < S.card)
    have hc1 : ((S.erase a).erase b).card = 1 := by rw [card_erase_of_mem (mem_erase.2 ⟨hab.symm, hbS⟩), card_erase_of_mem haS, hS3]
    obtain ⟨c, hcEq⟩ := card_eq_one.1 hc1
    have hcS : c ∈ S := mem_of_mem_erase (mem_of_mem_erase (hcEq ▸ mem_singleton_self c))
    have hac : a ≠ c := (ne_of_mem_erase (mem_of_mem_erase (hcEq ▸ mem_singleton_self c))).symm
    have hbc : b ≠ c := (ne_of_mem_erase (hcEq ▸ mem_singleton_self c)).symm
    have hS_eq3 : S = {a, b, c} := by rw [← insert_erase haS, ← insert_erase (mem_erase.2 ⟨hab.symm, hbS⟩), hcEq]
    have hgood_pair : ∃ u v w : P, u ∈ S ∧ v ∈ S ∧ w ∈ S ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ S = {u, v, w} ∧
        ∃ E ∈ OutY, y0 ∉ E ∧ u ∈ E ∧ v ∈ E := by
      obtain ⟨Eab, hEabHp, hEabNe, hEabSub, haEab, hbEab⟩ := hline_HY a (mem_of_mem_erase (hSsub haS)) b (mem_of_mem_erase (hSsub hbS)) hab
      obtain ⟨Eac, hEacHp, hEacNe, hEacSub, haEac, hcEac⟩ := hline_HY a (mem_of_mem_erase (hSsub haS)) c (mem_of_mem_erase (hSsub hcS)) hac
      obtain ⟨Ebc, hEbcHp, hEbcNe, hEbcSub, hbEbc, hcEbc⟩ := hline_HY b (mem_of_mem_erase (hSsub hbS)) c (mem_of_mem_erase (hSsub hcS)) hbc
      by_cases h1 : Eab ∈ Out F L ∧ y0 ∉ Eab
      · exact ⟨a, b, c, haS, hbS, hcS, hab, hac, hbc, hS_eq3, Eab, mem_filter.2 ⟨h1.1, hEabSub⟩, h1.2, haEab, hbEab⟩
      by_cases h2 : Eac ∈ Out F L ∧ y0 ∉ Eac
      · exact ⟨a, c, b, haS, hcS, hbS, hac, hab, hbc.symm, by rw [hS_eq3]; ext x; simp only [mem_insert, mem_singleton]; tauto,
          Eac, mem_filter.2 ⟨h2.1, hEacSub⟩, h2.2, haEac, hcEac⟩
      by_cases h3 : Ebc ∈ Out F L ∧ y0 ∉ Ebc
      · exact ⟨b, c, a, hbS, hcS, haS, hbc, hab.symm, hac.symm, by rw [hS_eq3]; ext x; simp only [mem_insert, mem_singleton]; tauto,
          Ebc, mem_filter.2 ⟨h3.1, hEbcSub⟩, h3.2, hbEbc, hcEbc⟩
      -- Onmogelijk dat alle drie (Eab, Eac, Ebc) slecht zijn (in Anc of door y0):
      exfalso
      have hbad : ∀ E u v : Line → P → P → Prop, True := fun _ _ _ => trivial
      have hclassify : ∀ (E : Line) (u v : P), E ∈ Hp F L → E ≠ L → E \ L ⊆ Y → u ∈ S → v ∈ S → u ≠ v →
          u ∈ E → v ∈ E → ¬ (E ∈ Out F L ∧ y0 ∉ E) → E ∈ Anc F L ∨ (E ∈ OutY ∧ y0 ∈ E) := by
        intro E u v hHp hne hsub _ _ _ _ _ hng
        rcases hp_cases hHp with rfl | hA | hO
        · exact absurd rfl hne
        · exact Or.inl hA
        · exact Or.inr ⟨mem_filter.2 ⟨hO, hsub⟩, by by_contra h; exact hng ⟨hO, h⟩⟩
      have hno2O : ∀ (E1 E2 : Line) (u v w : P), E1 ∈ OutY → E2 ∈ OutY → y0 ∈ E1 → y0 ∈ E2 →
          u ∈ S → v ∈ S → w ∈ S → u ≠ v → u ≠ w → v ≠ w → u ∈ E1 → v ∈ E1 → u ∈ E2 → w ∈ E2 → False := by
        intro E1 E2 u v w h1O h2O hy1 hy2 huS hvS hwS huv huw hvw hu1 hv1 hu2 hw2
        have hEq : E1 = E2 := g.eq (mem_filter.1 (mem_filter.1 h1O).1).1 (mem_filter.1 (mem_filter.1 h2O).1).1
          (ne_of_mem_erase (hSsub huS)).symm hy1 hu1 hy2 hu2
        obtain ⟨_, _, hle3, _, _⟩ := s6_eq1_o5_props g hL h6 hx0S (mem_of_mem_erase (hSsub huS)) (hSo5 u huS)
        have h3 := hle3 E1 (mem_thru.2 ⟨h1O, hu1⟩)
        have h4 : ({y0, u, v, w} : Finset P) ⊆ E1 \ L := fun z hz => by
          rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hy1, (mem_sdiff.1 (mem_of_mem_erase hy0Y)).2⟩
          rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hu1, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (hSsub huS)))).2⟩
          rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hv1, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (hSsub hvS)))).2⟩
          rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hEq ▸ hw2, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (hSsub hwS)))).2⟩
        have hc4 : ({y0, u, v, w} : Finset P).card = 4 := by
          rw [card_insert_of_notMem (by simp [(ne_of_mem_erase (hSsub huS)).symm, (ne_of_mem_erase (hSsub hvS)).symm, (ne_of_mem_erase (hSsub hwS)).symm]),
              card_insert_of_notMem (by simp [huv, huw]), card_pair hvw]
        have := hc4 ▸ card_le_card h4; omega
      have hno2A : ∀ (E1 E2 : Line) (u v w : P), E1 ∈ Anc F L → E2 ∈ Anc F L →
          u ∈ S → v ∈ S → w ∈ S → u ≠ v → u ≠ w → v ≠ w → u ∈ E1 → v ∈ E1 → u ∈ E2 → w ∈ E2 → False := by
        intro E1 E2 u v w h1A h2A huS hvS hwS huv huw hvw hu1 hv1 hu2 hw2
        obtain ⟨_, hA1, _, _, hAp⟩ := s6_eq1_o5_props g hL h6 hx0S (mem_of_mem_erase (hSsub huS)) (hSo5 u huS)
        have hEq : E1 = E2 := card_le_one.1 hA1 E1 (mem_thru.2 ⟨h1A, hu1⟩) E2 (mem_thru.2 ⟨h2A, hu2⟩)
        have h2 := (hAp E1 (mem_thru.2 ⟨h1A, hu1⟩)).1
        have h3 : ({u, v, w} : Finset P) ⊆ E1 \ L := fun z hz => by
          rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hu1, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (hSsub huS)))).2⟩
          rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hv1, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (hSsub hvS)))).2⟩
          rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hEq ▸ hw2, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (hSsub hwS)))).2⟩
        have hc3 : ({u, v, w} : Finset P).card = 3 := by rw [card_insert_of_notMem (by simp [huv, huw]), card_pair hvw]
        have := hc3 ▸ card_le_card h3; omega
      rcases hclassify Eab a b hEabHp hEabNe hEabSub haS hbS hab haEab hbEab h1 with h1A | ⟨h1O, hy1⟩ <;>
        rcases hclassify Eac a c hEacHp hEacNe hEacSub haS hcS hac haEac hcEac h2 with h2A | ⟨h2O, hy2⟩ <;>
        rcases hclassify Ebc b c hEbcHp hEbcNe hEbcSub hbS hcS hbc hbEbc hcEbc h3 with h3A | ⟨h3O, hy3⟩
      · exact hno2A Eab Eac a b c h1A h2A haS hbS hcS hab hac hbc haEab hbEab haEac hcEac
      · exact hno2A Eab Eac a b c h1A h2A haS hbS hcS hab hac hbc haEab hbEab haEac hcEac
      · exact hno2A Eab Ebc b a c h1A h3A hbS haS hcS hab.symm hbc hac hbEab haEab hbEbc hcEbc
      · exact hno2O Eac Ebc c a b h2O h3O hy2 hy3 hcS haS hbS hac.symm hbc.symm hab hcEac haEac hcEbc hbEbc
      · exact hno2A Eac Ebc c a b h2A h3A hcS haS hbS hac.symm hbc.symm hab hcEac haEac hcEbc hbEbc
      · exact hno2O Eab Ebc b a c h1O h3O hy1 hy3 hbS haS hcS hab.symm hbc hac hbEab haEab hbEbc hcEbc
      · exact hno2O Eab Eac a b c h1O h2O hy1 hy2 haS hbS hcS hab hac hbc haEab hbEab haEac hcEac
      · exact hno2O Eab Eac a b c h1O h2O hy1 hy2 haS hbS hcS hab hac hbc haEab hbEab haEac hcEac
    obtain ⟨u, v, w, huS, hvS, hwS, huv, huw, hvw, hSuvw, E, hEO, hy0E, huE, hvE⟩ := hgood_pair
    by_cases hwE : w ∈ E
    · exact hsing E hEO hy0E (fun p hp => by
        rcases mem_insert.1 (hSuvw ▸ hp) with rfl | h; exact huE
        rcases mem_insert.1 h with rfl | h; exact hvE; rw [mem_singleton.1 h]; exact hwE)
    · obtain ⟨_, _, hle3, h3o, _⟩ := s6_eq1_o5_props g hL h6 hx0S (mem_of_mem_erase (hSsub huS)) (hSo5 u huS)
      have hE_le3 := hle3 E (mem_thru.2 ⟨hEO, huE⟩)
      have hE_ge2 := two_sdiff g (mem_union_right _ (mem_filter.1 hEO).1)
      by_cases hE2 : (E \ L).card = 2
      · have hEeq : E = {u, v} := by
          have hsub : ({u, v} : Finset P) ⊆ E \ L := fun z hz => by
            rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨huE, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (hSsub huS)))).2⟩
            rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hvE, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (hSsub hvS)))).2⟩
          rw [← out_sdiff (mem_filter.1 hEO).1]
          exact (eq_of_subset_of_card_le hsub (by rw [card_pair huv, hE2])).symm
        obtain ⟨F2, hF2O, hwF2, hyF2, huF2, hvF2⟩ := hOut_avoid3 w hwS y0 u v
          (ne_of_mem_erase (hSsub hwS)).symm huw hvw
        refine hpair_disj2 E F2 hEO hF2O hy0E hyF2 (by
          rw [hEeq, disjoint_left]; intro z hz1 hz2
          rcases mem_insert.1 hz1 with rfl | h; exact huF2 hz2; exact hvF2 ((mem_singleton.1 h) ▸ hz2))
          (fun p hp => by
            rcases mem_insert.1 (hSuvw ▸ hp) with rfl | h; exact Or.inl huE
            rcases mem_insert.1 h with rfl | h; exact Or.inl hvE; rw [mem_singleton.1 h]; exact Or.inr hwF2)
      · have hE3 : (E \ L).card = 3 := by omega
        -- E is een 3-lijn in OutY met u, v ∈ E, y0 ∉ E, w ∉ E → {u, w} ∈ OutY en {v, q2} ∈ OutY!
        have hR : ((Y \ (E \ L)).erase y0).erase w = (Y \ (E \ L)).erase y0 \ {w} := by ext z; simp [mem_erase, mem_sdiff]; tauto
        have hYdiff3 : (Y \ (E \ L)).card = 3 := by rw [card_sdiff_of_subset (mem_filter.1 hEO).2, hY6, hE3]
        have hy0_in : y0 ∈ Y \ (E \ L) := mem_sdiff.2 ⟨hy0Y, fun h => hy0E (mem_sdiff.1 h).1⟩
        have hw_in : w ∈ (Y \ (E \ L)).erase y0 := mem_erase.2 ⟨ne_of_mem_erase (hSsub hwS), mem_sdiff.2 ⟨mem_of_mem_erase (hSsub hwS), fun h => hwE (mem_sdiff.1 h).1⟩⟩
        have h1q : (((Y \ (E \ L)).erase y0).erase w).card = 1 := by rw [card_erase_of_mem hw_in, card_erase_of_mem hy0_in, hYdiff3]
        obtain ⟨q2, hq2Eq⟩ := card_eq_one.1 h1q
        have hq2_mem := hq2Eq ▸ mem_singleton_self q2
        have hq2w : q2 ≠ w := ne_of_mem_erase hq2_mem
        have hq2y0 : q2 ≠ y0 := ne_of_mem_erase (mem_of_mem_erase hq2_mem)
        have hq2diff : q2 ∈ Y \ (E \ L) := mem_of_mem_erase (mem_of_mem_erase hq2_mem)
        have hq2u : q2 ≠ u := fun h => (mem_sdiff.1 hq2diff).2 (h ▸ mem_sdiff.2 ⟨huE, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (hSsub huS)))).2⟩)
        have huwO : ({u, w} : Line) ∈ OutY := h3o E (mem_thru.2 ⟨hEO, huE⟩) hE3 w (mem_of_mem_erase hw_in)
        obtain ⟨_, _, _, h3ov, _⟩ := s6_eq1_o5_props g hL h6 hx0S (mem_of_mem_erase (hSsub hvS)) (hSo5 v hvS)
        have hvqO : ({v, q2} : Line) ∈ OutY := h3ov E (mem_thru.2 ⟨hEO, hvE⟩) hE3 q2 hq2diff
        refine hpair_disj2 {u, w} {v, q2} huwO hvqO
          (by simp [(ne_of_mem_erase (hSsub huS)).symm, (ne_of_mem_erase (hSsub hwS)).symm])
          (by simp [(ne_of_mem_erase (hSsub hvS)).symm, hq2y0.symm])
          (by rw [disjoint_left]; intro z h1 h2
              rcases mem_insert.1 h1 with rfl | h1 <;> rcases mem_insert.1 h2 with rfl | h2
              · exact huv rfl
              · exact hq2u (mem_singleton.1 h2).symm
              · exact hvw (mem_singleton.1 h1)
              · exact hq2w ((mem_singleton.1 h2).symm.trans (mem_singleton.1 h1)))
          (fun p hp => by
            rcases mem_insert.1 (hSuvw ▸ hp) with rfl | h; exact Or.inl (mem_insert_self _ _)
            rcases mem_insert.1 h with rfl | h; exact Or.inr (mem_insert_self _ _)
            rw [mem_singleton.1 h]; exact Or.inl (mem_insert_of_mem (mem_singleton_self _)))

/-! ## 3. Cykeltruc voor `|R3| + |R2| ≤ 5` (met `deg_{Ccp}(z) ≤ 4` en optionele vermijding) -/

private theorem s6_eq1_r2_pick_avoid_clean {F : Finset Line} {L : Line} (g : Space F)
    {b : P} (hbL : b ∈ L) (hrb2 : r F L b = 2) {c : P} (hcL : c ∉ L) :
    ∃ M ∈ thru (Anc F L) b, c ∉ M := by
  have h2 : 1 < (thru (Anc F L) b).card := by unfold r at hrb2; omega
  obtain ⟨M1, hM1, M2, hM2, hne⟩ := one_lt_card.1 h2
  by_cases hc1 : c ∈ M1
  · exact ⟨M2, hM2, fun hc2 => hne (g.eq (mem_filter.1 (mem_thru.1 hM1).1).1 (mem_filter.1 (mem_thru.1 hM2).1).1
      (fun (h : c = b) => hcL (by rw [h]; exact hbL)) hc1 (mem_thru.1 hM1).2 hc2 (mem_thru.1 hM2).2)⟩
  · exact ⟨M1, hM1, hc1⟩

private theorem s6_eq1_copy_plan_le5 {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {x0 : P} (hx0S : x0 ∈ S6 F L)
    (y0 : P) (hy0Y : y0 ∈ (univ \ L).erase x0)
    (hsum_le5 : (L.filter (fun a => r F L a = 3)).card + (L.filter (fun a => r F L a = 2)).card ≤ 5)
    (hR3_le4 : (L.filter (fun a => r F L a = 3)).card ≤ 4)
    (avoidM : Option Line)
    (havoid_ok : ∀ M_av, avoidM = some M_av →
      M_av ∈ Anc F L ∧ y0 ∉ M_av ∧
      (L.filter (fun a => r F L a = 3)).card = 2 ∧
      (L.filter (fun a => r F L a = 2)).card = 3 ∧
      (∀ a ∈ L.filter (fun a => r F L a = 3), M_av ∉ thru (Anc F L) a) ∧
      (∀ a ∈ L.filter (fun a => r F L a = 3), ∀ M ∈ thru (Anc F L) a, y0 ∈ M → Disjoint (M \ L) (M_av \ L))) :
    let Y := (univ \ L).erase x0
    let R3 := L.filter (fun a => r F L a = 3)
    let R2 := L.filter (fun a => r F L a = 2)
    ∃ (Ccp : Finset Line) (cpCol : Line → P),
      Ccp ⊆ Anc F L ∧
      (∀ M ∈ Ccp, cpCol M ∈ Y.erase y0 ∧ cpCol M ∉ M) ∧
      (∀ M ∈ Ccp, ∀ N ∈ Ccp, M ≠ N → cpCol M = cpCol N → Disjoint M N) ∧
      (∀ a ∈ R3, (Ccp ∩ thru (Anc F L) a).card = 2) ∧
      (∀ b ∈ R2, (Ccp ∩ thru (Anc F L) b).card = 1) ∧
      (∀ z ∈ Y.erase y0, (Ccp.filter (fun M => z ∈ M)).card ≤ 4) ∧
      (∀ M_av, avoidM = some M_av → M_av ∉ Ccp) := by
  classical
  let Y := (univ \ L).erase x0
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem ((filter_subset _ _) hx0S), card_outside_seven h6]
  let Y5 := Y.erase y0
  have hY5 : Y5.card = 5 := by rw [card_erase_of_mem hy0Y, hY6]
  let R3 := L.filter (fun a => r F L a = 3)
  let R2 := L.filter (fun a => r F L a = 2)
  change R3.card + R2.card ≤ 5 at hsum_le5
  change R3.card ≤ 4 at hR3_le4
  change ∀ M_av, avoidM = some M_av →
      M_av ∈ Anc F L ∧ y0 ∉ M_av ∧ R3.card = 2 ∧ R2.card = 3 ∧
      (∀ a ∈ R3, M_av ∉ thru (Anc F L) a) ∧
      (∀ a ∈ R3, ∀ M ∈ thru (Anc F L) a, y0 ∈ M → Disjoint (M \ L) (M_av \ L)) at havoid_ok
  have hR32_disj : Disjoint R3 R2 := disjoint_left.2 fun a h1 h2 => by
    have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2; omega
  have hAnc_uniq : ∀ M ∈ Anc F L, ∀ a b : P, a ∈ L → b ∈ L → a ∈ M → b ∈ M → a = b := fun M hMA a b haL hbL haM hbM => by
    by_contra hne; exact (mem_filter.1 hMA).2.1 (g.eq (mem_filter.1 hMA).1 hL hne haM hbM haL hbL)
  -- Hulpfunctie: uit een injectieve toewijzing van kleuren C2 ⊆ Y5 naar R2 kies één lijn per b ∈ R2 die zijn kleur mijdt!
  have hassign_R2 : ∀ (S2 : Finset P) (C2 : Finset P), S2 ⊆ R2 → C2 ⊆ Y5 → S2.card ≤ C2.card →
      ∀ (fcol : P → P), (∀ b ∈ S2, fcol b ∈ C2) → (∀ b1 ∈ S2, ∀ b2 ∈ S2, fcol b1 = fcol b2 → b1 = b2) →
      ∃ fLine : P → Line, ∀ b ∈ S2, fLine b ∈ thru (Anc F L) b ∧ fcol b ∉ fLine b := by
    intro S2 C2 hS2 hC2 _ fcol hfmem _
    have hex : ∀ b : P, ∃ M : Line, b ∈ S2 → M ∈ thru (Anc F L) b ∧ fcol b ∉ M := fun b => by
      by_cases hb : b ∈ S2
      · obtain ⟨M, hMb, hnot⟩ := s6_eq1_r2_pick_avoid_clean g (mem_filter.1 (hS2 hb)).1 (mem_filter.1 (hS2 hb)).2
          (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (hC2 (hfmem b hb))))).2
        exact ⟨M, fun _ => ⟨hMb, hnot⟩⟩
      · exact ⟨∅, fun h => absurd h hb⟩
    exact ⟨fun b => Classical.choose (hex b), fun b hb => Classical.choose_spec (hex b) hb⟩
  -- Hulplemma: voor elk a ∈ R3 zijn er unieke e_y0 = {y0, w(a)} en 2 overige lijnen in Y5!
  have hr3_y0_line : ∀ a ∈ R3, ∃ M ∈ thru (Anc F L) a, ∃ w ∈ Y5, M \ L = {y0, w} := fun a ha => by
    obtain ⟨hEqY, h2, _⟩ := s6_eq1_r3_partition g h6 hx0S (mem_filter.1 ha).1 (mem_filter.1 ha).2
    obtain ⟨M, hMa, hyM⟩ := mem_biUnion.1 (hEqY.symm ▸ hy0Y)
    have hM2 := h2 M hMa
    obtain ⟨w, hwML, hwy0⟩ := exists_mem_ne (s := M \ L) (by omega) y0
    have hwY5 : w ∈ Y5 := mem_erase.2 ⟨hwy0, s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 hMa).1 hwML⟩
    have hMeq : M \ L = {y0, w} := (eq_of_subset_of_card_le (fun z hz => by
      rcases mem_insert.1 hz with rfl | hz; exact hyM; rw [mem_singleton.1 hz]; exact hwML) (by rw [card_pair hwy0.symm, hM2])).symm
    exact ⟨M, hMa, w, hwY5, hMeq⟩
  -- Graadtelling hulplemma: als Ccp ⊆ (R3 ∪ R2).biUnion (thru Anc) en elk a ∈ R3 ∪ R2 zit in Ccp met paarsgewijs disjuncte lijnen,
  -- en er is een anker a_miss ∈ R3 ∪ R2 waarvan GEEN lijn in Ccp het punt z bevat, dan deg_{Ccp}(z) ≤ 4!
  have hdeg_of_miss : ∀ (Ccp : Finset Line) (z : P),
      (∀ M ∈ Ccp, ∃ a ∈ R3 ∪ R2, M ∈ thru (Anc F L) a) →
      (∀ M ∈ Ccp, ∀ N ∈ Ccp, M ≠ N → z ∈ M → z ∈ N → ∀ a ∈ L, a ∈ M → a ∉ N) →
      (∃ a0 ∈ R3 ∪ R2, ∀ M ∈ Ccp, M ∈ thru (Anc F L) a0 → z ∉ M) →
      (Ccp.filter (fun M => z ∈ M)).card ≤ 4 := by
    intro Ccp z howner hdiff ⟨a0, ha0, ha0miss⟩
    have hle : (Ccp.filter (fun M => z ∈ M)).card ≤ ((R3 ∪ R2).erase a0).card := by
      refine countVia (Ccp.filter (fun M => z ∈ M)) ((R3 ∪ R2).erase a0) (fun M a => M ∈ thru (Anc F L) a) ?_ ?_
      · intro M hM; obtain ⟨hMC, hzM⟩ := mem_filter.1 hM
        obtain ⟨a, haU, hMa⟩ := howner M hMC
        have hane : a ≠ a0 := fun h => ha0miss M hMC (h ▸ hMa) hzM
        exact ⟨a, mem_erase.2 ⟨hane, haU⟩, hMa⟩
      · intro M1 hM1 M2 hM2 a ha h1 h2
        by_contra hne
        have haL : a ∈ L := by
          rcases mem_union.1 (mem_of_mem_erase ha) with h | h <;> exact (mem_filter.1 h).1
        exact hdiff M1 (mem_filter.1 hM1).1 M2 (mem_filter.1 hM2).1 hne (mem_filter.1 hM1).2 (mem_filter.1 hM2).2
          a haL (mem_thru.1 h1).2 (mem_thru.1 h2).2
    rw [card_erase_of_mem ha0, card_union_of_disjoint hR32_disj] at hle
    have hpos : 0 < R3.card + R2.card := by
      have := card_pos.2 ⟨a0, ha0⟩; rw [card_union_of_disjoint hR32_disj] at this; exact this
    omega
  -- Hulplemma: twee lijnen uit Anc door hetzelfde z ∈ Y hebben altijd verschillende ankers!
  have hdiff_anc_Y : ∀ M ∈ Anc F L, ∀ N ∈ Anc F L, M ≠ N → ∀ z ∈ Y, z ∈ M → z ∈ N → ∀ a ∈ L, a ∈ M → a ∉ N :=
    fun M hM N hN hne z hzY hzM hzN a haL haM haN =>
      hne (g.eq (mem_filter.1 hM).1 (mem_filter.1 hN).1 (fun (h : z = a) => (mem_sdiff.1 (mem_of_mem_erase hzY)).2 (by rw [h]; exact haL)) hzM haM hzN haN)
  -- Gevalsplitsing op k = R3.card: k = 0, k = 1, of k ≥ 2!
  by_cases hk0 : R3.card = 0
  · -- k = 0: R2.card ≤ 5, injectieve toewijzing R2 → Y5!
    have hR2_le5 : R2.card ≤ Y5.card := by omega
    obtain ⟨C2, hC2_sub, hC2_card⟩ := exists_subset_card_eq hR2_le5
    let e : ↥R2 ≃ ↥C2 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hC2_card])
    let fcol (b : P) : P := if h : b ∈ R2 then (e ⟨b, h⟩).val else y0
    have hfmem : ∀ b ∈ R2, fcol b ∈ C2 := fun b hb => by simp only [fcol, dite_eq_left hb]; exact (e ⟨b, hb⟩).property
    have hfinj : ∀ b1 ∈ R2, ∀ b2 ∈ R2, fcol b1 = fcol b2 → b1 = b2 := fun b1 h1 b2 h2 hEq => by
      simp only [fcol, dite_eq_left h1, dite_eq_left h2] at hEq
      exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
    obtain ⟨fLine, hfLine⟩ := hassign_R2 R2 C2 (Subset.refl _) hC2_sub (le_of_eq hC2_card.symm) fcol hfmem hfinj
    have hfL_inj : ∀ b1 ∈ R2, ∀ b2 ∈ R2, fLine b1 = fLine b2 → b1 = b2 := fun b1 h1 b2 h2 hEq =>
      hAnc_uniq _ (mem_thru.1 (hfLine b1 h1).1).1 b1 b2 (mem_filter.1 h1).1 (mem_filter.1 h2).1
        (mem_thru.1 (hfLine b1 h1).1).2 (hEq ▸ (mem_thru.1 (hfLine b2 h2).1).2)
    let Ccp := R2.image fLine
    let cpCol (M : Line) : P := if h : ∃ b ∈ R2, M = fLine b then fcol (Classical.choose h) else y0
    have hcpCol_eq : ∀ b ∈ R2, cpCol (fLine b) = fcol b := fun b hb => by
      have hex : ∃ b' ∈ R2, fLine b = fLine b' := ⟨b, hb, rfl⟩
      simp only [cpCol, dite_eq_left hex]
      rw [hfL_inj _ (Classical.choose_spec hex).1 b hb (Classical.choose_spec hex).2.symm]
    refine ⟨Ccp, cpCol,
      fun M hM => by obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; exact (mem_thru.1 (hfLine b hb).1).1,
      fun M hM => by obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; rw [hcpCol_eq b hb]; exact ⟨hC2_sub (hfmem b hb), (hfLine b hb).2⟩,
      fun M hM N hN hne hEq => by
        obtain ⟨b1, h1, rfl⟩ := mem_image.1 hM; obtain ⟨b2, h2, rfl⟩ := mem_image.1 hN
        rw [hcpCol_eq b1 h1, hcpCol_eq b2 h2] at hEq
        exact absurd (congrArg fLine (hfinj b1 h1 b2 h2 hEq)) hne,
      fun a ha => by have hpos : 0 < R3.card := card_pos.2 ⟨a, ha⟩; omega,
      fun b hb => by
        have hEq1 : Ccp ∩ thru (Anc F L) b = {fLine b} := by
          ext M; simp only [Ccp, mem_inter, mem_image, mem_singleton]; constructor
          · rintro ⟨⟨b', hb', rfl⟩, hMb⟩
            have hbb' : b' = b := hAnc_uniq _ (mem_thru.1 hMb).1 b' b (mem_filter.1 hb').1 (mem_filter.1 hb).1
              (mem_thru.1 (hfLine b' hb').1).2 (mem_thru.1 hMb).2
            rw [hbb']
          · rintro rfl; exact ⟨⟨b, hb, rfl⟩, (hfLine b hb).1⟩
        rw [hEq1, card_singleton],
      fun z hz => by
        by_cases hR2lt : R2.card ≤ 4
        · exact (card_le_card (filter_subset _ _)).trans (card_image_le.trans hR2lt)
        · have hR25 : R2.card = 5 := by omega
          have hC2eq : C2 = Y5 := eq_of_subset_of_card_le hC2_sub (by rw [hC2_card, hY5]; omega)
          let bz := (e.symm ⟨z, hC2eq.symm ▸ hz⟩).val
          have hbz : bz ∈ R2 := (e.symm ⟨z, hC2eq.symm ▸ hz⟩).property
          have hfbz : fcol bz = z := by simp only [fcol, dite_eq_left hbz]; exact congrArg Subtype.val (e.apply_symm_apply _)
          refine hdeg_of_miss Ccp z
            (fun M hM => by obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; exact ⟨b, mem_union_right _ hb, (hfLine b hb).1⟩)
            (fun M hM N hN hne hzM hzN a haL haM haN => by
              obtain ⟨b1, h1, rfl⟩ := mem_image.1 hM; obtain ⟨b2, h2, rfl⟩ := mem_image.1 hN
              exact hdiff_anc_Y _ (mem_thru.1 (hfLine b1 h1).1).1 _ (mem_thru.1 (hfLine b2 h2).1).1 hne z (mem_of_mem_erase hz) hzM hzN a haL haM haN)
            ⟨bz, mem_union_right _ hbz, fun M hM hMbz => by
              obtain ⟨b, hb, rfl⟩ := mem_image.1 hM
              have hbbz : b = bz := hAnc_uniq _ (mem_thru.1 hMbz).1 b bz (mem_filter.1 hb).1 (mem_filter.1 hbz).1
                (mem_thru.1 (hfLine b hb).1).2 (mem_thru.1 hMbz).2
              rw [hbbz]; exact hfbz ▸ (hfLine bz hbz).2⟩,
      fun M_av hav => absurd (havoid_ok M_av hav).2.2.1 (by omega)⟩
  by_cases hk1 : R3.card = 1
  · -- k = 1: a0 ∈ R3 (e0 = {y0, w1}, f1, f2), R2.card ≤ 4!
    obtain ⟨a0, ha0Eq⟩ := card_eq_one.1 hk1
    have ha0 : a0 ∈ R3 := ha0Eq ▸ mem_singleton_self a0
    obtain ⟨e0, he0a0, w1, hw1Y5, he0Eq⟩ := hr3_y0_line a0 ha0
    obtain ⟨hEqY0, h2_0, hpd0⟩ := s6_eq1_r3_partition g h6 hx0S (mem_filter.1 ha0).1 (mem_filter.1 ha0).2
    have hrem2 : ((thru (Anc F L) a0).erase e0).card = 2 := by
      rw [card_erase_of_mem he0a0]; have := (mem_filter.1 ha0).2; unfold r at this; omega
    obtain ⟨f1, f2, hf12, hf12Eq⟩ := card_eq_two.1 hrem2
    have hf1a0 : f1 ∈ thru (Anc F L) a0 := mem_of_mem_erase (hf12Eq ▸ mem_insert_self _ _)
    have hf2a0 : f2 ∈ thru (Anc F L) a0 := mem_of_mem_erase (hf12Eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hf1_ne_e0 : f1 ≠ e0 := ne_of_mem_erase (hf12Eq ▸ mem_insert_self _ _)
    have hf2_ne_e0 : f2 ≠ e0 := ne_of_mem_erase (hf12Eq ▸ mem_insert_of_mem (mem_singleton_self _))
    let Crem := Y5.erase w1
    have hCrem4 : Crem.card = 4 := by rw [card_erase_of_mem hw1Y5, hY5]
    have hf1_sub : f1 \ L ⊆ Crem := fun z hz => by
      have hzY := s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 hf1a0).1 hz
      have hdisj : Disjoint (f1 \ L) (e0 \ L) := hpd0 hf1a0 he0a0 hf1_ne_e0
      have hd := disjoint_left.1 hdisj hz
      exact mem_erase.2 ⟨fun h => hd (he0Eq.symm ▸ h ▸ mem_insert_of_mem (mem_singleton_self _)),
        mem_erase.2 ⟨fun h => hd (he0Eq.symm ▸ h ▸ mem_insert_self _ _), hzY⟩⟩
    have hf2_sub : f2 \ L ⊆ Crem := fun z hz => by
      have hzY := s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 hf2a0).1 hz
      have hdisj : Disjoint (f2 \ L) (e0 \ L) := hpd0 hf2a0 he0a0 hf2_ne_e0
      have hd := disjoint_left.1 hdisj hz
      exact mem_erase.2 ⟨fun h => hd (he0Eq.symm ▸ h ▸ mem_insert_of_mem (mem_singleton_self _)),
        mem_erase.2 ⟨fun h => hd (he0Eq.symm ▸ h ▸ mem_insert_self _ _), hzY⟩⟩
    have hf12_cov : ∀ z ∈ Crem, z ∈ f1 \ L ∨ z ∈ f2 \ L := fun z hz => by
      have hzY : z ∈ (univ \ L).erase x0 := mem_of_mem_erase (mem_of_mem_erase hz)
      obtain ⟨M, hMa, hzM⟩ := mem_biUnion.1 (hEqY0.symm ▸ hzY)
      by_cases hMe0 : M = e0
      · exfalso; rw [hMe0, he0Eq] at hzM
        rcases mem_insert.1 hzM with h | h; exact ne_of_mem_erase (mem_of_mem_erase hz) h
        exact ne_of_mem_erase hz (mem_singleton.1 h)
      · rcases mem_insert.1 (hf12Eq ▸ mem_erase.2 ⟨hMe0, hMa⟩) with rfl | h
        · exact Or.inl hzM
        · exact Or.inr ((mem_singleton.1 h) ▸ hzM)
    have hdisj_e0_f1 : Disjoint (e0 \ L) (f1 \ L) := hpd0 he0a0 hf1a0 hf1_ne_e0.symm
    have hdisj_e0_f2 : Disjoint (e0 \ L) (f2 \ L) := hpd0 he0a0 hf2a0 hf2_ne_e0.symm
    by_cases hR2_le3 : R2.card ≤ 3
    · -- R2.card ≤ 3: w1 krijgt f1, c2 ∈ Crem krijgt e0, overige 3 kleuren Crem.erase c2 voor R2!
      obtain ⟨c2, hc2C⟩ := card_pos.1 (by omega : 0 < Crem.card)
      have hC3 : R2.card ≤ (Crem.erase c2).card := by rw [card_erase_of_mem hc2C, hCrem4]; omega
      obtain ⟨C2, hC2_sub, hC2_card⟩ := exists_subset_card_eq hC3
      let e : ↥R2 ≃ ↥C2 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hC2_card])
      let fcol (b : P) : P := if h : b ∈ R2 then (e ⟨b, h⟩).val else y0
      have hfmem : ∀ b ∈ R2, fcol b ∈ C2 := fun b hb => by simp only [fcol, dite_eq_left hb]; exact (e ⟨b, hb⟩).property
      have hfinj : ∀ b1 ∈ R2, ∀ b2 ∈ R2, fcol b1 = fcol b2 → b1 = b2 := fun b1 h1 b2 h2 hEq => by
        simp only [fcol, dite_eq_left h1, dite_eq_left h2] at hEq
        exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
      obtain ⟨fLine, hfLine⟩ := hassign_R2 R2 C2 (Subset.refl _) (hC2_sub.trans ((erase_subset _ _).trans (erase_subset _ _)))
        (le_of_eq hC2_card.symm) fcol hfmem hfinj
      have hfL_inj : ∀ b1 ∈ R2, ∀ b2 ∈ R2, fLine b1 = fLine b2 → b1 = b2 := fun b1 h1 b2 h2 hEq =>
        hAnc_uniq _ (mem_thru.1 (hfLine b1 h1).1).1 b1 b2 (mem_filter.1 h1).1 (mem_filter.1 h2).1
          (mem_thru.1 (hfLine b1 h1).1).2 (hEq ▸ (mem_thru.1 (hfLine b2 h2).1).2)
      have hfL_ne_a0 : ∀ b ∈ R2, ∀ M ∈ thru (Anc F L) a0, fLine b ≠ M := fun b hb M hMa h => by
        have hba : b = a0 := hAnc_uniq M (mem_thru.1 hMa).1 b a0 (mem_filter.1 hb).1 (mem_filter.1 ha0).1
          (h ▸ (mem_thru.1 (hfLine b hb).1).2) (mem_thru.1 hMa).2
        exact disjoint_left.1 hR32_disj ha0 (hba ▸ hb)
      let Ccp := insert e0 (insert f1 (R2.image fLine))
      let cpCol (M : Line) : P :=
        if M = e0 then c2 else if M = f1 then w1
        else if h : ∃ b ∈ R2, M = fLine b then fcol (Classical.choose h) else y0
      have hc_e0 : cpCol e0 = c2 := by simp [cpCol]
      have hc_f1 : cpCol f1 = w1 := by simp [cpCol, hf1_ne_e0]
      have hc_b : ∀ b ∈ R2, cpCol (fLine b) = fcol b := fun b hb => by
        have hex : ∃ b' ∈ R2, fLine b = fLine b' := ⟨b, hb, rfl⟩
        simp only [cpCol, ite_eq_right (hfL_ne_a0 b hb e0 he0a0), ite_eq_right (hfL_ne_a0 b hb f1 hf1a0), dite_eq_left hex]
        rw [hfL_inj _ (Classical.choose_spec hex).1 b hb (Classical.choose_spec hex).2.symm]
      have hcol_disj : ∀ b ∈ R2, fcol b ≠ c2 ∧ fcol b ≠ w1 := fun b hb =>
        ⟨ne_of_mem_erase (hC2_sub (hfmem b hb)), ne_of_mem_erase (mem_of_mem_erase (hC2_sub (hfmem b hb)))⟩
      refine ⟨Ccp, cpCol,
        fun M hM => by
          rcases mem_insert.1 hM with rfl | hM; exact (mem_thru.1 he0a0).1
          rcases mem_insert.1 hM with rfl | hM; exact (mem_thru.1 hf1a0).1
          obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; exact (mem_thru.1 (hfLine b hb).1).1,
        fun M hM => by
          rcases mem_insert.1 hM with rfl | hM
          · rw [hc_e0]; refine ⟨mem_of_mem_erase hc2C, fun h => ?_⟩
            have hc2e0 : c2 ∈ ({y0, w1} : Finset P) := he0Eq ▸ mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hc2C)))).2⟩
            rcases mem_insert.1 hc2e0 with h' | h'; exact ne_of_mem_erase (mem_of_mem_erase hc2C) h'
            exact ne_of_mem_erase hc2C (mem_singleton.1 h')
          rcases mem_insert.1 hM with rfl | hM
          · rw [hc_f1]; exact ⟨hw1Y5, fun h => ne_of_mem_erase (hf1_sub (mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase hw1Y5))).2⟩)) rfl⟩
          · obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; rw [hc_b b hb]
            exact ⟨mem_of_mem_erase (mem_of_mem_erase (hC2_sub (hfmem b hb))), (hfLine b hb).2⟩,
        fun M hM N hN hne hEq => by
          exfalso
          rcases mem_insert.1 hM with hM0 | hM <;> rcases mem_insert.1 hN with hN0 | hN
          · exact hne (hM0.trans hN0.symm)
          · rw [hM0] at hEq
            rcases mem_insert.1 hN with hN1 | hN
            · rw [hN1, hc_e0, hc_f1] at hEq; exact ne_of_mem_erase hc2C hEq
            · obtain ⟨b, hb, rfl⟩ := mem_image.1 hN; rw [hc_e0, hc_b b hb] at hEq; exact (hcol_disj b hb).1 hEq.symm
          · rw [hN0] at hEq
            rcases mem_insert.1 hM with hM1 | hM
            · rw [hM1, hc_f1, hc_e0] at hEq; exact ne_of_mem_erase hc2C hEq.symm
            · obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; rw [hc_b b hb, hc_e0] at hEq; exact (hcol_disj b hb).1 hEq
          · rcases mem_insert.1 hM with hM1 | hM <;> rcases mem_insert.1 hN with hN1 | hN
            · exact hne (hM1.trans hN1.symm)
            · rw [hM1] at hEq; obtain ⟨b, hb, rfl⟩ := mem_image.1 hN; rw [hc_f1, hc_b b hb] at hEq; exact (hcol_disj b hb).2 hEq.symm
            · rw [hN1] at hEq; obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; rw [hc_b b hb, hc_f1] at hEq; exact (hcol_disj b hb).2 hEq
            · obtain ⟨b1, h1, rfl⟩ := mem_image.1 hM; obtain ⟨b2, h2, rfl⟩ := mem_image.1 hN
              rw [hc_b b1 h1, hc_b b2 h2] at hEq; exact hne (congrArg fLine (hfinj b1 h1 b2 h2 hEq)),
        fun a ha => by
          have hae : a = a0 := mem_singleton.1 (ha0Eq ▸ ha); rw [hae]
          have hEq2 : Ccp ∩ thru (Anc F L) a0 = {e0, f1} := by
            ext M; simp only [Ccp, mem_inter, mem_insert, mem_image, mem_singleton]; constructor
            · rintro ⟨hM0 | hM1 | ⟨b, hb, rfl⟩, hMa⟩
              · exact Or.inl hM0
              · exact Or.inr hM1
              · exact absurd rfl (hfL_ne_a0 b hb (fLine b) hMa)
            · rintro (rfl | rfl); exact ⟨Or.inl rfl, he0a0⟩; exact ⟨Or.inr (Or.inl rfl), hf1a0⟩
          rw [hEq2, card_pair hf1_ne_e0.symm],
        fun b hb => by
          have hEq1 : Ccp ∩ thru (Anc F L) b = {fLine b} := by
            ext M; simp only [Ccp, mem_inter, mem_insert, mem_image, mem_singleton]; constructor
            · rintro ⟨hM0 | hM1 | ⟨b', hb', rfl⟩, hMb⟩
              · exact absurd ((hAnc_uniq e0 (mem_thru.1 he0a0).1 b a0 (mem_filter.1 hb).1 (mem_filter.1 ha0).1 (hM0 ▸ (mem_thru.1 hMb).2) (mem_thru.1 he0a0).2) ▸ hb) (disjoint_left.1 hR32_disj ha0)
              · exact absurd ((hAnc_uniq f1 (mem_thru.1 hf1a0).1 b a0 (mem_filter.1 hb).1 (mem_filter.1 ha0).1 (hM1 ▸ (mem_thru.1 hMb).2) (mem_thru.1 hf1a0).2) ▸ hb) (disjoint_left.1 hR32_disj ha0)
              · have hbb' : b' = b := hAnc_uniq _ (mem_thru.1 hMb).1 b' b (mem_filter.1 hb').1 (mem_filter.1 hb).1
                  (mem_thru.1 (hfLine b' hb').1).2 (mem_thru.1 hMb).2
                rw [hbb']
            · rintro rfl; exact ⟨Or.inr (Or.inr ⟨b, hb, rfl⟩), (hfLine b hb).1⟩
          rw [hEq1, card_singleton],
        fun z hz => by
          have hle : (Ccp.filter (fun M => z ∈ M)).card ≤ (R3 ∪ R2).card := by
            refine countVia (Ccp.filter (fun M => z ∈ M)) (R3 ∪ R2) (fun M a => M ∈ thru (Anc F L) a) ?_ ?_
            · intro M hM
              rcases mem_insert.1 (mem_filter.1 hM).1 with rfl | hM1; exact ⟨a0, mem_union_left _ ha0, he0a0⟩
              rcases mem_insert.1 hM1 with rfl | hM2; exact ⟨a0, mem_union_left _ ha0, hf1a0⟩
              obtain ⟨b, hb, rfl⟩ := mem_image.1 hM2; exact ⟨b, mem_union_right _ hb, (hfLine b hb).1⟩
            · intro M1 h1 M2 h2 a ha hMa1 hMa2; by_contra hne
              have haL : a ∈ L := by rcases mem_union.1 ha with h | h <;> exact (mem_filter.1 h).1
              exact hdiff_anc_Y M1 (mem_thru.1 hMa1).1 M2 (mem_thru.1 hMa2).1 hne z (mem_of_mem_erase hz)
                (mem_filter.1 h1).2 (mem_filter.1 h2).2 a haL (mem_thru.1 hMa1).2 (mem_thru.1 hMa2).2
          rw [card_union_of_disjoint hR32_disj] at hle; omega,
        fun M_av hav => absurd (havoid_ok M_av hav).2.2.1 (by omega)⟩
    · -- k = 1, R2.card = 4!
      have hR2_4 : R2.card = 4 := by omega
      by_cases hex_disj : ∃ b0 ∈ R2, ∃ eA ∈ thru (Anc F L) b0, y0 ∉ eA ∧ w1 ∉ eA
      · -- Geval A: eA ∈ b0 mijdt {y0, w1}; |eA \ L| ≤ 3, dus ∃ c2 ∈ Crem \ (eA \ L)!
        obtain ⟨b0, hb0, eA, heAb0, hy0A, hw1A⟩ := hex_disj
        have heA_sub : eA \ L ⊆ Crem := fun z hz =>
          mem_erase.2 ⟨fun h => hw1A (h ▸ (mem_sdiff.1 hz).1),
            mem_erase.2 ⟨fun h => hy0A (h ▸ (mem_sdiff.1 hz).1), s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 heAb0).1 hz⟩⟩
        have heA_lt4 : (eA \ L).card < 4 := by
          by_contra hge4
          have hEqC : eA \ L = Crem := eq_of_subset_of_card_le heA_sub (by omega)
          have h1o : ((thru (Anc F L) b0).erase eA).card = 1 := by
            rw [card_erase_of_mem heAb0]; have := (mem_filter.1 hb0).2; unfold r at this; omega
          obtain ⟨eB, heBEq⟩ := card_eq_one.1 h1o
          have heBb0 : eB ∈ thru (Anc F L) b0 := mem_of_mem_erase (heBEq ▸ mem_singleton_self eB)
          have heB_ne : eB ≠ eA := ne_of_mem_erase (heBEq ▸ mem_singleton_self eB)
          have heB_sub : eB \ L ⊆ {y0, w1} := fun z hz => by
            have hzY := s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 heBb0).1 hz
            by_cases hzy0 : z = y0; · exact hzy0 ▸ mem_insert_self _ _
            by_cases hzw1 : z = w1; · exact hzw1 ▸ mem_insert_of_mem (mem_singleton_self _)
            exfalso
            have hzC : z ∈ eA \ L := hEqC.symm ▸ mem_erase.2 ⟨hzw1, mem_erase.2 ⟨hzy0, hzY⟩⟩
            exact heB_ne (g.eq (mem_filter.1 (mem_thru.1 heBb0).1).1 (mem_filter.1 (mem_thru.1 heAb0).1).1
              (fun (h : z = b0) => (mem_sdiff.1 hz).2 (by rw [h]; exact (mem_filter.1 hb0).1))
              (mem_sdiff.1 hz).1 (mem_thru.1 heBb0).2 (mem_sdiff.1 hzC).1 (mem_thru.1 heAb0).2)
          have h2B := two_sdiff g (mem_union_left _ (mem_thru.1 heBb0).1)
          have heBeq : eB \ L = {y0, w1} := eq_of_subset_of_card_le heB_sub (by rw [card_pair (ne_of_mem_erase hw1Y5).symm]; omega)
          have hEq0 : eB = e0 := g.eq (mem_filter.1 (mem_thru.1 heBb0).1).1 (mem_filter.1 (mem_thru.1 he0a0).1).1 (ne_of_mem_erase hw1Y5).symm
            (mem_sdiff.1 (heBeq.symm ▸ mem_insert_self _ _)).1 (mem_sdiff.1 (heBeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
            (mem_sdiff.1 (he0Eq.symm ▸ mem_insert_self _ _)).1 (mem_sdiff.1 (he0Eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
          have hba : b0 = a0 := hAnc_uniq e0 (mem_thru.1 he0a0).1 b0 a0 (mem_filter.1 hb0).1 (mem_filter.1 ha0).1
            (hEq0 ▸ (mem_thru.1 heBb0).2) (mem_thru.1 he0a0).2
          exact disjoint_left.1 hR32_disj ha0 (hba ▸ hb0)
        obtain ⟨c2, hc2diff⟩ := card_pos.1 (by rw [card_sdiff_of_subset heA_sub, hCrem4]; omega : 0 < (Crem \ (eA \ L)).card)
        have hc2C : c2 ∈ Crem := (mem_sdiff.1 hc2diff).1
        have hc2notA : c2 ∉ eA := fun h => (mem_sdiff.1 hc2diff).2 (mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hc2C)))).2⟩)
        let R2r := R2.erase b0; let C3 := Crem.erase c2
        have hcard3 : R2r.card = C3.card := by rw [card_erase_of_mem hb0, hR2_4, card_erase_of_mem hc2C, hCrem4]
        let e : ↥R2r ≃ ↥C3 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard3])
        let fcol (b : P) : P := if h : b ∈ R2r then (e ⟨b, h⟩).val else y0
        have hfmem : ∀ b ∈ R2r, fcol b ∈ C3 := fun b hb => by simp only [fcol, dite_eq_left hb]; exact (e ⟨b, hb⟩).property
        have hfinj : ∀ b1 ∈ R2r, ∀ b2 ∈ R2r, fcol b1 = fcol b2 → b1 = b2 := fun b1 h1 b2 h2 hEq => by
          simp only [fcol, dite_eq_left h1, dite_eq_left h2] at hEq
          exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
        obtain ⟨fLine, hfLine⟩ := hassign_R2 R2r C3 (erase_subset _ _) ((erase_subset _ _).trans (erase_subset _ _))
          (le_of_eq hcard3) fcol hfmem hfinj
        have hdisj_e0_eA : Disjoint e0 eA := by
          rw [disjoint_left]; intro z hz0 hzA
          by_cases hzL : z ∈ L
          · have hza : z = a0 := hAnc_uniq e0 (mem_thru.1 he0a0).1 z a0 hzL (mem_filter.1 ha0).1 hz0 (mem_thru.1 he0a0).2
            have hzb : z = b0 := hAnc_uniq eA (mem_thru.1 heAb0).1 z b0 hzL (mem_filter.1 hb0).1 hzA (mem_thru.1 heAb0).2
            exact disjoint_left.1 hR32_disj ha0 ((hza.symm.trans hzb) ▸ hb0)
          · have hz0' : z ∈ ({y0, w1} : Finset P) := he0Eq ▸ mem_sdiff.2 ⟨hz0, hzL⟩
            rcases mem_insert.1 hz0' with rfl | h; exact hy0A hzA; exact hw1A ((mem_singleton.1 h) ▸ hzA)
        have hne_a0_R2 : ∀ b ∈ R2, ∀ M ∈ thru (Anc F L) b, ∀ N ∈ thru (Anc F L) a0, M ≠ N := fun b hb M hMb N hNa h => by
          have hba := hAnc_uniq N (mem_thru.1 hNa).1 b a0 (mem_filter.1 hb).1 (mem_filter.1 ha0).1 (h ▸ (mem_thru.1 hMb).2) (mem_thru.1 hNa).2
          exact disjoint_left.1 hR32_disj ha0 (hba ▸ hb)
        have hfL_ne_b0 : ∀ b ∈ R2r, fLine b ≠ eA := fun b hb h => ne_of_mem_erase hb
          (hAnc_uniq eA (mem_thru.1 heAb0).1 b b0 (mem_filter.1 (mem_of_mem_erase hb)).1 (mem_filter.1 hb0).1
            (h ▸ (mem_thru.1 (hfLine b hb).1).2) (mem_thru.1 heAb0).2)
        have hfL_inj : ∀ b1 ∈ R2r, ∀ b2 ∈ R2r, fLine b1 = fLine b2 → b1 = b2 := fun b1 h1 b2 h2 hEq =>
          hAnc_uniq _ (mem_thru.1 (hfLine b1 h1).1).1 b1 b2 (mem_filter.1 (mem_of_mem_erase h1)).1 (mem_filter.1 (mem_of_mem_erase h2)).1
            (mem_thru.1 (hfLine b1 h1).1).2 (hEq ▸ (mem_thru.1 (hfLine b2 h2).1).2)
        let Ccp := insert e0 (insert f1 (insert eA (R2r.image fLine)))
        let cpCol (M : Line) : P :=
          if M = e0 ∨ M = eA then c2 else if M = f1 then w1
          else if h : ∃ b ∈ R2r, M = fLine b then fcol (Classical.choose h) else y0
        have hc_e0 : cpCol e0 = c2 := by simp [cpCol]
        have hc_eA : cpCol eA = c2 := by simp [cpCol]
        have hc_f1 : cpCol f1 = w1 := by simp [cpCol, hf1_ne_e0, (hne_a0_R2 b0 hb0 eA heAb0 f1 hf1a0).symm]
        have hc_b : ∀ b ∈ R2r, cpCol (fLine b) = fcol b := fun b hb => by
          have hex : ∃ b' ∈ R2r, fLine b = fLine b' := ⟨b, hb, rfl⟩
          simp only [cpCol, ite_eq_right (show ¬ (fLine b = e0 ∨ fLine b = eA) by
              rintro (h | h); exact hne_a0_R2 b (mem_of_mem_erase hb) _ (hfLine b hb).1 e0 he0a0 h; exact hfL_ne_b0 b hb h),
            ite_eq_right (hne_a0_R2 b (mem_of_mem_erase hb) _ (hfLine b hb).1 f1 hf1a0), dite_eq_left hex]
          rw [hfL_inj _ (Classical.choose_spec hex).1 b hb (Classical.choose_spec hex).2.symm]
        have hcol_disj : ∀ b ∈ R2r, fcol b ≠ c2 ∧ fcol b ≠ w1 := fun b hb =>
          ⟨ne_of_mem_erase (hfmem b hb), ne_of_mem_erase (mem_of_mem_erase (hfmem b hb))⟩
        refine ⟨Ccp, cpCol,
          fun M hM => by
            rcases mem_insert.1 hM with rfl | hM; exact (mem_thru.1 he0a0).1
            rcases mem_insert.1 hM with rfl | hM; exact (mem_thru.1 hf1a0).1
            rcases mem_insert.1 hM with rfl | hM; exact (mem_thru.1 heAb0).1
            obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; exact (mem_thru.1 (hfLine b hb).1).1,
          fun M hM => by
            rcases mem_insert.1 hM with rfl | hM
            · rw [hc_e0]; refine ⟨mem_of_mem_erase hc2C, fun h => ?_⟩
              have hc2e0 : c2 ∈ ({y0, w1} : Finset P) := he0Eq ▸ mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hc2C)))).2⟩
              rcases mem_insert.1 hc2e0 with h' | h'; exact ne_of_mem_erase (mem_of_mem_erase hc2C) h'
              exact ne_of_mem_erase hc2C (mem_singleton.1 h')
            rcases mem_insert.1 hM with rfl | hM
            · rw [hc_f1]; exact ⟨hw1Y5, fun h => ne_of_mem_erase (hf1_sub (mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase hw1Y5))).2⟩)) rfl⟩
            rcases mem_insert.1 hM with rfl | hM
            · rw [hc_eA]; exact ⟨mem_of_mem_erase hc2C, hc2notA⟩
            · obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; rw [hc_b b hb]
              exact ⟨mem_of_mem_erase (mem_of_mem_erase (hfmem b hb)), (hfLine b hb).2⟩,
          fun M hM N hN hne hEq => by
            rcases mem_insert.1 hM with hM0 | hM <;> rcases mem_insert.1 hN with hN0 | hN
            · exact absurd (hM0.trans hN0.symm) hne
            · rw [hM0] at hEq ⊢
              rcases mem_insert.1 hN with hN1 | hN
              · rw [hN1, hc_e0, hc_f1] at hEq; exact absurd hEq (ne_of_mem_erase hc2C)
              rcases mem_insert.1 hN with hNA | hN
              · rw [hNA]; exact hdisj_e0_eA
              · obtain ⟨b, hb, rfl⟩ := mem_image.1 hN; rw [hc_e0, hc_b b hb] at hEq; exact absurd hEq.symm (hcol_disj b hb).1
            · rw [hN0] at hEq ⊢
              rcases mem_insert.1 hM with hM1 | hM
              · rw [hM1, hc_f1, hc_e0] at hEq; exact absurd hEq.symm (ne_of_mem_erase hc2C)
              rcases mem_insert.1 hM with hMA | hM
              · rw [hMA]; exact hdisj_e0_eA.symm
              · obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; rw [hc_b b hb, hc_e0] at hEq; exact absurd hEq (hcol_disj b hb).1
            · rcases mem_insert.1 hM with hM1 | hM <;> rcases mem_insert.1 hN with hN1 | hN
              · exact absurd (hM1.trans hN1.symm) hne
              · rw [hM1] at hEq
                rcases mem_insert.1 hN with hNA | hN
                · rw [hNA, hc_f1, hc_eA] at hEq; exact absurd hEq.symm (ne_of_mem_erase hc2C)
                · obtain ⟨b, hb, rfl⟩ := mem_image.1 hN; rw [hc_f1, hc_b b hb] at hEq; exact absurd hEq.symm (hcol_disj b hb).2
              · rw [hN1] at hEq
                rcases mem_insert.1 hM with hMA | hM
                · rw [hMA, hc_eA, hc_f1] at hEq; exact absurd hEq (ne_of_mem_erase hc2C)
                · obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; rw [hc_b b hb, hc_f1] at hEq; exact absurd hEq (hcol_disj b hb).2
              · rcases mem_insert.1 hM with hMA | hM <;> rcases mem_insert.1 hN with hNA | hN
                · exact absurd (hMA.trans hNA.symm) hne
                · rw [hMA] at hEq; obtain ⟨b, hb, rfl⟩ := mem_image.1 hN; rw [hc_eA, hc_b b hb] at hEq; exact absurd hEq.symm (hcol_disj b hb).1
                · rw [hNA] at hEq; obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; rw [hc_b b hb, hc_eA] at hEq; exact absurd hEq (hcol_disj b hb).1
                · obtain ⟨b1, h1, rfl⟩ := mem_image.1 hM; obtain ⟨b2, h2, rfl⟩ := mem_image.1 hN
                  rw [hc_b b1 h1, hc_b b2 h2] at hEq; exact absurd (congrArg fLine (hfinj b1 h1 b2 h2 hEq)) hne,
          fun a ha => by
            have hae : a = a0 := mem_singleton.1 (ha0Eq ▸ ha); rw [hae]
            have hEq2 : Ccp ∩ thru (Anc F L) a0 = {e0, f1} := by
              ext M; simp only [Ccp, mem_inter, mem_insert, mem_image, mem_singleton]; constructor
              · rintro ⟨hM0 | hM1 | hMA | ⟨b, hb, rfl⟩, hMa⟩
                · exact Or.inl hM0
                · exact Or.inr hM1
                · exact absurd rfl (hne_a0_R2 b0 hb0 eA heAb0 eA (hMA ▸ hMa))
                · exact absurd rfl (hne_a0_R2 b (mem_of_mem_erase hb) _ (hfLine b hb).1 _ hMa)
              · rintro (rfl | rfl); exact ⟨Or.inl rfl, he0a0⟩; exact ⟨Or.inr (Or.inl rfl), hf1a0⟩
            rw [hEq2, card_pair hf1_ne_e0.symm],
          fun b hb => by
            by_cases hbb0 : b = b0
            · rw [hbb0]
              have hEq1 : Ccp ∩ thru (Anc F L) b0 = {eA} := by
                ext M; simp only [Ccp, mem_inter, mem_insert, mem_image, mem_singleton]; constructor
                · rintro ⟨hM0 | hM1 | hMA | ⟨b', hb', rfl⟩, hMb⟩
                  · exact absurd rfl (hne_a0_R2 b0 hb0 e0 (hM0 ▸ hMb) e0 he0a0)
                  · exact absurd rfl (hne_a0_R2 b0 hb0 f1 (hM1 ▸ hMb) f1 hf1a0)
                  · exact hMA
                  · exact absurd (hAnc_uniq _ (mem_thru.1 hMb).1 b' b0 (mem_filter.1 (mem_of_mem_erase hb')).1 (mem_filter.1 hb0).1
                      (mem_thru.1 (hfLine b' hb').1).2 (mem_thru.1 hMb).2) (ne_of_mem_erase hb')
                · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inl rfl)), heAb0⟩
              rw [hEq1, card_singleton]
            · have hb' : b ∈ R2r := mem_erase.2 ⟨hbb0, hb⟩
              have hEq1 : Ccp ∩ thru (Anc F L) b = {fLine b} := by
                ext M; simp only [Ccp, mem_inter, mem_insert, mem_image, mem_singleton]; constructor
                · rintro ⟨hM0 | hM1 | hMA | ⟨b1, hb1, rfl⟩, hMb⟩
                  · exact absurd rfl (hne_a0_R2 b hb e0 (hM0 ▸ hMb) e0 he0a0)
                  · exact absurd rfl (hne_a0_R2 b hb f1 (hM1 ▸ hMb) f1 hf1a0)
                  · exact absurd (hAnc_uniq eA (mem_thru.1 heAb0).1 b b0 (mem_filter.1 hb).1 (mem_filter.1 hb0).1
                      (hMA ▸ (mem_thru.1 hMb).2) (mem_thru.1 heAb0).2) hbb0
                  · rw [hAnc_uniq _ (mem_thru.1 hMb).1 b1 b (mem_filter.1 (mem_of_mem_erase hb1)).1 (mem_filter.1 hb).1
                      (mem_thru.1 (hfLine b1 hb1).1).2 (mem_thru.1 hMb).2]
                · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr ⟨b, hb', rfl⟩)), (hfLine b hb').1⟩
              rw [hEq1, card_singleton],
          fun z hz => by
            refine hdeg_of_miss Ccp z
              (fun M hM => by
                rcases mem_insert.1 hM with rfl | hM; exact ⟨a0, mem_union_left _ ha0, he0a0⟩
                rcases mem_insert.1 hM with rfl | hM; exact ⟨a0, mem_union_left _ ha0, hf1a0⟩
                rcases mem_insert.1 hM with rfl | hM; exact ⟨b0, mem_union_right _ hb0, heAb0⟩
                obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; exact ⟨b, mem_union_right _ (mem_of_mem_erase hb), (hfLine b hb).1⟩)
              (fun M hM N hN hne hzM hzN a haL haM haN => by
                have hMA : M ∈ Anc F L := by
                  rcases mem_insert.1 hM with rfl | hM; exact (mem_thru.1 he0a0).1
                  rcases mem_insert.1 hM with rfl | hM; exact (mem_thru.1 hf1a0).1
                  rcases mem_insert.1 hM with rfl | hM; exact (mem_thru.1 heAb0).1
                  obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; exact (mem_thru.1 (hfLine b hb).1).1
                have hNA : N ∈ Anc F L := by
                  rcases mem_insert.1 hN with rfl | hN; exact (mem_thru.1 he0a0).1
                  rcases mem_insert.1 hN with rfl | hN; exact (mem_thru.1 hf1a0).1
                  rcases mem_insert.1 hN with rfl | hN; exact (mem_thru.1 heAb0).1
                  obtain ⟨b, hb, rfl⟩ := mem_image.1 hN; exact (mem_thru.1 (hfLine b hb).1).1
                exact hdiff_anc_Y M hMA N hNA hne z (mem_of_mem_erase hz) hzM hzN a haL haM haN) ?_
            by_cases hzw1 : z = w1
            · refine ⟨b0, mem_union_right _ hb0, fun M hM hMb0 => ?_⟩
              rcases mem_insert.1 hM with hM0 | hM; exact absurd rfl (hne_a0_R2 b0 hb0 e0 (hM0 ▸ hMb0) e0 he0a0)
              rcases mem_insert.1 hM with hM1 | hM; exact absurd rfl (hne_a0_R2 b0 hb0 f1 (hM1 ▸ hMb0) f1 hf1a0)
              rcases mem_insert.1 hM with hMA | hM; rw [hMA]; exact hzw1 ▸ hw1A
              obtain ⟨b, hb, rfl⟩ := mem_image.1 hM
              exact absurd (hAnc_uniq _ (mem_thru.1 hMb0).1 b b0 (mem_filter.1 (mem_of_mem_erase hb)).1 (mem_filter.1 hb0).1
                (mem_thru.1 (hfLine b hb).1).2 (mem_thru.1 hMb0).2) (ne_of_mem_erase hb)
            by_cases hzc2 : z = c2
            · refine ⟨b0, mem_union_right _ hb0, fun M hM hMb0 => ?_⟩
              rcases mem_insert.1 hM with hM0 | hM; exact absurd rfl (hne_a0_R2 b0 hb0 e0 (hM0 ▸ hMb0) e0 he0a0)
              rcases mem_insert.1 hM with hM1 | hM; exact absurd rfl (hne_a0_R2 b0 hb0 f1 (hM1 ▸ hMb0) f1 hf1a0)
              rcases mem_insert.1 hM with hMA | hM; rw [hMA]; exact hzc2 ▸ hc2notA
              obtain ⟨b, hb, rfl⟩ := mem_image.1 hM
              exact absurd (hAnc_uniq _ (mem_thru.1 hMb0).1 b b0 (mem_filter.1 (mem_of_mem_erase hb)).1 (mem_filter.1 hb0).1
                (mem_thru.1 (hfLine b hb).1).2 (mem_thru.1 hMb0).2) (ne_of_mem_erase hb)
            · have hzC3 : z ∈ C3 := mem_erase.2 ⟨hzc2, mem_erase.2 ⟨hzw1, hz⟩⟩
              let bz := (e.symm ⟨z, hzC3⟩).val
              have hbz : bz ∈ R2r := (e.symm ⟨z, hzC3⟩).property
              have hfbz : fcol bz = z := by simp only [fcol, dite_eq_left hbz]; exact congrArg Subtype.val (e.apply_symm_apply _)
              refine ⟨bz, mem_union_right _ (mem_of_mem_erase hbz), fun M hM hMbz => ?_⟩
              rcases mem_insert.1 hM with hM0 | hM; exact absurd rfl (hne_a0_R2 bz (mem_of_mem_erase hbz) e0 (hM0 ▸ hMbz) e0 he0a0)
              rcases mem_insert.1 hM with hM1 | hM; exact absurd rfl (hne_a0_R2 bz (mem_of_mem_erase hbz) f1 (hM1 ▸ hMbz) f1 hf1a0)
              rcases mem_insert.1 hM with hMA | hM
              · exact absurd (hAnc_uniq eA (mem_thru.1 heAb0).1 bz b0 (mem_filter.1 (mem_of_mem_erase hbz)).1 (mem_filter.1 hb0).1
                  (hMA ▸ (mem_thru.1 hMbz).2) (mem_thru.1 heAb0).2) (ne_of_mem_erase hbz)
              · obtain ⟨b, hb, rfl⟩ := mem_image.1 hM
                have hEqb := hAnc_uniq _ (mem_thru.1 hMbz).1 b bz (mem_filter.1 (mem_of_mem_erase hb)).1 (mem_filter.1 (mem_of_mem_erase hbz)).1
                  (mem_thru.1 (hfLine b hb).1).2 (mem_thru.1 hMbz).2
                rw [hEqb]; exact hfbz ▸ (hfLine bz hbz).2,
          fun M_av hav => absurd (havoid_ok M_av hav).2.2.1 (by omega)⟩
      · -- Geval B: alle 8 lijnen van R2 raken {y0, w1} → elke b ∈ R2 heeft een 2-lijn {y0, z} door y0!
        push Not at hex_disj
        have hb_y0 : ∀ b ∈ R2, ∃ M ∈ thru (Anc F L) b, y0 ∈ M ∧ w1 ∉ M := fun b hb => by
          obtain ⟨M, hMb, hnotw⟩ := s6_eq1_r2_pick_avoid_clean g (mem_filter.1 hb).1 (mem_filter.1 hb).2
            (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase hw1Y5))).2
          by_cases hy0M : y0 ∈ M
          · exact ⟨M, hMb, hy0M, hnotw⟩
          · exact absurd hnotw (not_not.2 (hex_disj b hb M hMb hy0M))
        -- Alle 4 lijnen van R2 door y0 hebben |(M \ L).erase y0| = 1 (want zij partitioneren Crem van kaart 4)!
        let fY (b : P) : Line := if h : b ∈ R2 then Classical.choose (hb_y0 b h) else ∅
        have hfY : ∀ b ∈ R2, fY b ∈ thru (Anc F L) b ∧ y0 ∈ fY b ∧ w1 ∉ fY b := fun b hb => by
          simp only [fY, dite_eq_left hb]; exact Classical.choose_spec (hb_y0 b hb)
        have hpdY : (R2 : Set P).PairwiseDisjoint (fun b => (fY b \ L).erase y0) := by
          intro b1 h1 b2 h2 hne; rw [Function.onFun, disjoint_left]; intro z hz1 hz2
          have hEqM := g.eq (mem_filter.1 (mem_thru.1 (hfY b1 h1).1).1).1 (mem_filter.1 (mem_thru.1 (hfY b2 h2).1).1).1
            (ne_of_mem_erase hz1).symm (hfY b1 h1).2.1 (mem_sdiff.1 (mem_of_mem_erase hz1)).1
            (hfY b2 h2).2.1 (mem_sdiff.1 (mem_of_mem_erase hz2)).1
          exact hne (hAnc_uniq _ (mem_thru.1 (hfY b1 h1).1).1 b1 b2 (mem_filter.1 h1).1 (mem_filter.1 h2).1
            (mem_thru.1 (hfY b1 h1).1).2 (hEqM ▸ (mem_thru.1 (hfY b2 h2).1).2))
        have hsubC : R2.biUnion (fun b => (fY b \ L).erase y0) ⊆ Crem := fun z hz => by
          obtain ⟨b, hb, hzM⟩ := mem_biUnion.1 hz
          exact mem_erase.2 ⟨fun h => (hfY b hb).2.2 (h ▸ (mem_sdiff.1 (mem_of_mem_erase hzM)).1),
            mem_erase.2 ⟨ne_of_mem_erase hzM, s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 (hfY b hb).1).1 (mem_of_mem_erase hzM)⟩⟩
        have hge1Y : ∀ b ∈ R2, 1 ≤ ((fY b \ L).erase y0).card := fun b hb => by
          have h2 := two_sdiff g (mem_union_left _ (mem_thru.1 (hfY b hb).1).1)
          rw [card_erase_of_mem (mem_sdiff.2 ⟨(hfY b hb).2.1, (mem_sdiff.1 (mem_of_mem_erase hy0Y)).2⟩)]; omega
        obtain ⟨b0, hb0⟩ := card_pos.1 (by omega : 0 < R2.card)
        have hb0_c1 : ((fY b0 \ L).erase y0).card = 1 := by
          by_contra hne
          have hge2 : 2 ≤ ((fY b0 \ L).erase y0).card := by have := hge1Y b0 hb0; omega
          have hsum5 : 5 ≤ ∑ b ∈ R2, ((fY b \ L).erase y0).card := by
            rw [← add_sum_erase _ _ hb0]
            have hrest := card_nsmul_le_sum (R2.erase b0) (fun b => ((fY b \ L).erase y0).card) 1
              (fun b hb => hge1Y b (mem_of_mem_erase hb))
            change (R2.erase b0).card * 1 ≤ _ at hrest; rw [card_erase_of_mem hb0, hR2_4] at hrest; omega
          have hle4 := card_le_card hsubC; rw [card_biUnion hpdY, hCrem4] at hle4; omega
        obtain ⟨z0, hz0Eq⟩ := card_eq_one.1 hb0_c1
        have hz0C : z0 ∈ Crem := hsubC (mem_biUnion.2 ⟨b0, hb0, hz0Eq ▸ mem_singleton_self z0⟩)
        have heY_eq : fY b0 \ L = {y0, z0} := by
          rw [← insert_erase (mem_sdiff.2 ⟨(hfY b0 hb0).2.1, (mem_sdiff.1 (mem_of_mem_erase hy0Y)).2⟩), hz0Eq]
        -- Kies fStar ∈ {f1, f2} dat z0 mijdt, en c2 ∈ Crem \ (fStar \ L)!
        have hex_fStar : ∃ fStar : Line, fStar ∈ thru (Anc F L) a0 ∧ fStar ≠ e0 ∧
            fStar \ L ⊆ Crem ∧ (fStar \ L).card = 2 ∧ z0 ∉ fStar := by
          by_cases hz0f1 : z0 ∈ f1 \ L
          · exact ⟨f2, hf2a0, hf2_ne_e0, hf2_sub, h2_0 f2 hf2a0, fun hz2 =>
              disjoint_left.1 (show Disjoint (f1 \ L) (f2 \ L) from hpd0 hf1a0 hf2a0 hf12) hz0f1 (mem_sdiff.2 ⟨hz2, (mem_sdiff.1 hz0f1).2⟩)⟩
          · exact ⟨f1, hf1a0, hf1_ne_e0, hf1_sub, h2_0 f1 hf1a0, fun hz1 =>
              hz0f1 (mem_sdiff.2 ⟨hz1, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hz0C)))).2⟩)⟩
        obtain ⟨fStar, hfSa0, hfS_ne_e0, hfS_sub, hfS_c2, hz0notfS⟩ := hex_fStar
        obtain ⟨c2, hc2diff⟩ := card_pos.1 (by rw [card_sdiff_of_subset hfS_sub, hCrem4, hfS_c2]; omega : 0 < (Crem \ (fStar \ L)).card)
        have hc2C : c2 ∈ Crem := (mem_sdiff.1 hc2diff).1
        have hc2notfS : c2 ∉ fStar := fun h => (mem_sdiff.1 hc2diff).2 (mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hc2C)))).2⟩)
        let R2r := R2.erase b0; let C3 := Crem.erase c2
        have hcard3 : R2r.card = C3.card := by rw [card_erase_of_mem hb0, hR2_4, card_erase_of_mem hc2C, hCrem4]
        let e : ↥R2r ≃ ↥C3 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard3])
        let fcol (b : P) : P := if h : b ∈ R2r then (e ⟨b, h⟩).val else y0
        have hfmem : ∀ b ∈ R2r, fcol b ∈ C3 := fun b hb => by simp only [fcol, dite_eq_left hb]; exact (e ⟨b, hb⟩).property
        have hfinj : ∀ b1 ∈ R2r, ∀ b2 ∈ R2r, fcol b1 = fcol b2 → b1 = b2 := fun b1 h1 b2 h2 hEq => by
          simp only [fcol, dite_eq_left h1, dite_eq_left h2] at hEq
          exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
        obtain ⟨fLine, hfLine⟩ := hassign_R2 R2r C3 (erase_subset _ _) ((erase_subset _ _).trans (erase_subset _ _))
          (le_of_eq hcard3) fcol hfmem hfinj
        have hne_a0_R2 : ∀ b ∈ R2, ∀ M ∈ thru (Anc F L) b, ∀ N ∈ thru (Anc F L) a0, M ≠ N := fun b hb M hMb N hNa h => by
          have hba := hAnc_uniq N (mem_thru.1 hNa).1 b a0 (mem_filter.1 hb).1 (mem_filter.1 ha0).1 (h ▸ (mem_thru.1 hMb).2) (mem_thru.1 hNa).2
          exact disjoint_left.1 hR32_disj ha0 (hba ▸ hb)
        have hdisj_fS_eY : Disjoint fStar (fY b0) := by
          rw [disjoint_left]; intro z hz1 hz2
          by_cases hzL : z ∈ L
          · have hza := hAnc_uniq fStar (mem_thru.1 hfSa0).1 z a0 hzL (mem_filter.1 ha0).1 hz1 (mem_thru.1 hfSa0).2
            have hzb := hAnc_uniq (fY b0) (mem_thru.1 (hfY b0 hb0).1).1 z b0 hzL (mem_filter.1 hb0).1 hz2 (mem_thru.1 (hfY b0 hb0).1).2
            exact disjoint_left.1 hR32_disj ha0 ((hza.symm.trans hzb) ▸ hb0)
          · have hz2' : z ∈ ({y0, z0} : Finset P) := heY_eq ▸ mem_sdiff.2 ⟨hz2, hzL⟩
            rcases mem_insert.1 hz2' with rfl | h
            · exact ne_of_mem_erase (mem_of_mem_erase (hfS_sub (mem_sdiff.2 ⟨hz1, hzL⟩))) rfl
            · exact hz0notfS ((mem_singleton.1 h) ▸ hz1)
        have hfL_ne_b0 : ∀ b ∈ R2r, fLine b ≠ fY b0 := fun b hb h => ne_of_mem_erase hb
          (hAnc_uniq (fY b0) (mem_thru.1 (hfY b0 hb0).1).1 b b0 (mem_filter.1 (mem_of_mem_erase hb)).1 (mem_filter.1 hb0).1
            (h ▸ (mem_thru.1 (hfLine b hb).1).2) (mem_thru.1 (hfY b0 hb0).1).2)
        have hfL_inj : ∀ b1 ∈ R2r, ∀ b2 ∈ R2r, fLine b1 = fLine b2 → b1 = b2 := fun b1 h1 b2 h2 hEq =>
          hAnc_uniq _ (mem_thru.1 (hfLine b1 h1).1).1 b1 b2 (mem_filter.1 (mem_of_mem_erase h1)).1 (mem_filter.1 (mem_of_mem_erase h2)).1
            (mem_thru.1 (hfLine b1 h1).1).2 (hEq ▸ (mem_thru.1 (hfLine b2 h2).1).2)
        let Ccp := insert e0 (insert fStar (insert (fY b0) (R2r.image fLine)))
        let cpCol (M : Line) : P :=
          if M = e0 then c2 else if M = fStar ∨ M = fY b0 then w1
          else if h : ∃ b ∈ R2r, M = fLine b then fcol (Classical.choose h) else y0
        have hc_e0 : cpCol e0 = c2 := by simp [cpCol]
        have hc_fS : cpCol fStar = w1 := by simp [cpCol, hfS_ne_e0]
        have hc_eY : cpCol (fY b0) = w1 := by simp [cpCol, hne_a0_R2 b0 hb0 (fY b0) (hfY b0 hb0).1 e0 he0a0]
        have hc_b : ∀ b ∈ R2r, cpCol (fLine b) = fcol b := fun b hb => by
          have hex : ∃ b' ∈ R2r, fLine b = fLine b' := ⟨b, hb, rfl⟩
          simp only [cpCol, ite_eq_right (hne_a0_R2 b (mem_of_mem_erase hb) _ (hfLine b hb).1 e0 he0a0),
            ite_eq_right (show ¬ (fLine b = fStar ∨ fLine b = fY b0) by
              rintro (h | h); exact hne_a0_R2 b (mem_of_mem_erase hb) _ (hfLine b hb).1 fStar hfSa0 h; exact hfL_ne_b0 b hb h),
            dite_eq_left hex]
          rw [hfL_inj _ (Classical.choose_spec hex).1 b hb (Classical.choose_spec hex).2.symm]
        have hcol_disj : ∀ b ∈ R2r, fcol b ≠ c2 ∧ fcol b ≠ w1 := fun b hb =>
          ⟨ne_of_mem_erase (hfmem b hb), ne_of_mem_erase (mem_of_mem_erase (hfmem b hb))⟩
        have hc2not_e0 : c2 ∉ e0 := fun h => by
          have hc2e0 : c2 ∈ ({y0, w1} : Finset P) := he0Eq ▸ mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hc2C)))).2⟩
          rcases mem_insert.1 hc2e0 with h' | h'; exact ne_of_mem_erase (mem_of_mem_erase hc2C) h'
          exact ne_of_mem_erase hc2C (mem_singleton.1 h')
        refine ⟨Ccp, cpCol,
          fun M hM => by
            rcases mem_insert.1 hM with rfl | hM; exact (mem_thru.1 he0a0).1
            rcases mem_insert.1 hM with rfl | hM; exact (mem_thru.1 hfSa0).1
            rcases mem_insert.1 hM with rfl | hM; exact (mem_thru.1 (hfY b0 hb0).1).1
            obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; exact (mem_thru.1 (hfLine b hb).1).1,
          fun M hM => by
            rcases mem_insert.1 hM with rfl | hM; · rw [hc_e0]; exact ⟨mem_of_mem_erase hc2C, hc2not_e0⟩
            rcases mem_insert.1 hM with rfl | hM
            · rw [hc_fS]; exact ⟨hw1Y5, fun h => ne_of_mem_erase (hfS_sub (mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase hw1Y5))).2⟩)) rfl⟩
            rcases mem_insert.1 hM with rfl | hM; · rw [hc_eY]; exact ⟨hw1Y5, (hfY b0 hb0).2.2⟩
            · obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; rw [hc_b b hb]
              exact ⟨mem_of_mem_erase (mem_of_mem_erase (hfmem b hb)), (hfLine b hb).2⟩,
          fun M hM N hN hne hEq => by
            rcases mem_insert.1 hM with hM0 | hM <;> rcases mem_insert.1 hN with hN0 | hN
            · exact absurd (hM0.trans hN0.symm) hne
            · rw [hM0] at hEq
              rcases mem_insert.1 hN with hNS | hN
              · rw [hNS, hc_e0, hc_fS] at hEq; exact absurd hEq (ne_of_mem_erase hc2C)
              rcases mem_insert.1 hN with hNY | hN
              · rw [hNY, hc_e0, hc_eY] at hEq; exact absurd hEq (ne_of_mem_erase hc2C)
              · obtain ⟨b, hb, rfl⟩ := mem_image.1 hN; rw [hc_e0, hc_b b hb] at hEq; exact absurd hEq.symm (hcol_disj b hb).1
            · rw [hN0] at hEq
              rcases mem_insert.1 hM with hMS | hM
              · rw [hMS, hc_fS, hc_e0] at hEq; exact absurd hEq.symm (ne_of_mem_erase hc2C)
              rcases mem_insert.1 hM with hMY | hM
              · rw [hMY, hc_eY, hc_e0] at hEq; exact absurd hEq.symm (ne_of_mem_erase hc2C)
              · obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; rw [hc_b b hb, hc_e0] at hEq; exact absurd hEq (hcol_disj b hb).1
            · rcases mem_insert.1 hM with hMS | hM <;> rcases mem_insert.1 hN with hNS | hN
              · exact absurd (hMS.trans hNS.symm) hne
              · rw [hMS] at hEq ⊢
                rcases mem_insert.1 hN with hNY | hN
                · rw [hNY]; exact hdisj_fS_eY
                · obtain ⟨b, hb, rfl⟩ := mem_image.1 hN; rw [hc_fS, hc_b b hb] at hEq; exact absurd hEq.symm (hcol_disj b hb).2
              · rw [hNS] at hEq ⊢
                rcases mem_insert.1 hM with hMY | hM
                · rw [hMY]; exact hdisj_fS_eY.symm
                · obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; rw [hc_b b hb, hc_fS] at hEq; exact absurd hEq (hcol_disj b hb).2
              · rcases mem_insert.1 hM with hMY | hM <;> rcases mem_insert.1 hN with hNY | hN
                · exact absurd (hMY.trans hNY.symm) hne
                · rw [hMY] at hEq; obtain ⟨b, hb, rfl⟩ := mem_image.1 hN; rw [hc_eY, hc_b b hb] at hEq; exact absurd hEq.symm (hcol_disj b hb).2
                · rw [hNY] at hEq; obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; rw [hc_b b hb, hc_eY] at hEq; exact absurd hEq (hcol_disj b hb).2
                · obtain ⟨b1, h1, rfl⟩ := mem_image.1 hM; obtain ⟨b2, h2, rfl⟩ := mem_image.1 hN
                  rw [hc_b b1 h1, hc_b b2 h2] at hEq; exact absurd (congrArg fLine (hfinj b1 h1 b2 h2 hEq)) hne,
          fun a ha => by
            have hae : a = a0 := mem_singleton.1 (ha0Eq ▸ ha); rw [hae]
            have hEq2 : Ccp ∩ thru (Anc F L) a0 = {e0, fStar} := by
              ext M; simp only [Ccp, mem_inter, mem_insert, mem_image, mem_singleton]; constructor
              · rintro ⟨hM0 | hMS | hMY | ⟨b, hb, rfl⟩, hMa⟩
                · exact Or.inl hM0
                · exact Or.inr hMS
                · exact absurd rfl (hne_a0_R2 b0 hb0 (fY b0) (hfY b0 hb0).1 (fY b0) (hMY ▸ hMa))
                · exact absurd rfl (hne_a0_R2 b (mem_of_mem_erase hb) _ (hfLine b hb).1 _ hMa)
              · rintro (rfl | rfl); exact ⟨Or.inl rfl, he0a0⟩; exact ⟨Or.inr (Or.inl rfl), hfSa0⟩
            rw [hEq2, card_pair hfS_ne_e0.symm],
          fun b hb => by
            by_cases hbb0 : b = b0
            · rw [hbb0]
              have hEq1 : Ccp ∩ thru (Anc F L) b0 = {fY b0} := by
                ext M; simp only [Ccp, mem_inter, mem_insert, mem_image, mem_singleton]; constructor
                · rintro ⟨hM0 | hMS | hMY | ⟨b', hb', rfl⟩, hMb⟩
                  · exact absurd rfl (hne_a0_R2 b0 hb0 e0 (hM0 ▸ hMb) e0 he0a0)
                  · exact absurd rfl (hne_a0_R2 b0 hb0 fStar (hMS ▸ hMb) fStar hfSa0)
                  · exact hMY
                  · exact absurd (hAnc_uniq _ (mem_thru.1 hMb).1 b' b0 (mem_filter.1 (mem_of_mem_erase hb')).1 (mem_filter.1 hb0).1
                      (mem_thru.1 (hfLine b' hb').1).2 (mem_thru.1 hMb).2) (ne_of_mem_erase hb')
                · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inl rfl)), (hfY b0 hb0).1⟩
              rw [hEq1, card_singleton]
            · have hb' : b ∈ R2r := mem_erase.2 ⟨hbb0, hb⟩
              have hEq1 : Ccp ∩ thru (Anc F L) b = {fLine b} := by
                ext M; simp only [Ccp, mem_inter, mem_insert, mem_image, mem_singleton]; constructor
                · rintro ⟨hM0 | hMS | hMY | ⟨b1, hb1, rfl⟩, hMb⟩
                  · exact absurd rfl (hne_a0_R2 b hb e0 (hM0 ▸ hMb) e0 he0a0)
                  · exact absurd rfl (hne_a0_R2 b hb fStar (hMS ▸ hMb) fStar hfSa0)
                  · exact absurd (hAnc_uniq (fY b0) (mem_thru.1 (hfY b0 hb0).1).1 b b0 (mem_filter.1 hb).1 (mem_filter.1 hb0).1
                      (hMY ▸ (mem_thru.1 hMb).2) (mem_thru.1 (hfY b0 hb0).1).2) hbb0
                  · rw [hAnc_uniq _ (mem_thru.1 hMb).1 b1 b (mem_filter.1 (mem_of_mem_erase hb1)).1 (mem_filter.1 hb).1
                      (mem_thru.1 (hfLine b1 hb1).1).2 (mem_thru.1 hMb).2]
                · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr ⟨b, hb', rfl⟩)), (hfLine b hb').1⟩
              rw [hEq1, card_singleton],
          fun z hz => by
            refine hdeg_of_miss Ccp z
              (fun M hM => by
                rcases mem_insert.1 hM with rfl | hM; exact ⟨a0, mem_union_left _ ha0, he0a0⟩
                rcases mem_insert.1 hM with rfl | hM; exact ⟨a0, mem_union_left _ ha0, hfSa0⟩
                rcases mem_insert.1 hM with rfl | hM; exact ⟨b0, mem_union_right _ hb0, (hfY b0 hb0).1⟩
                obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; exact ⟨b, mem_union_right _ (mem_of_mem_erase hb), (hfLine b hb).1⟩)
              (fun M hM N hN hne hzM hzN a haL haM haN => by
                have hMA : M ∈ Anc F L := by
                  rcases mem_insert.1 hM with rfl | hM; exact (mem_thru.1 he0a0).1
                  rcases mem_insert.1 hM with rfl | hM; exact (mem_thru.1 hfSa0).1
                  rcases mem_insert.1 hM with rfl | hM; exact (mem_thru.1 (hfY b0 hb0).1).1
                  obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; exact (mem_thru.1 (hfLine b hb).1).1
                have hNA : N ∈ Anc F L := by
                  rcases mem_insert.1 hN with rfl | hN; exact (mem_thru.1 he0a0).1
                  rcases mem_insert.1 hN with rfl | hN; exact (mem_thru.1 hfSa0).1
                  rcases mem_insert.1 hN with rfl | hN; exact (mem_thru.1 (hfY b0 hb0).1).1
                  obtain ⟨b, hb, rfl⟩ := mem_image.1 hN; exact (mem_thru.1 (hfLine b hb).1).1
                exact hdiff_anc_Y M hMA N hNA hne z (mem_of_mem_erase hz) hzM hzN a haL haM haN) ?_
            by_cases hzw1 : z = w1
            · refine ⟨b0, mem_union_right _ hb0, fun M hM hMb0 => ?_⟩
              rcases mem_insert.1 hM with hM0 | hM; exact absurd rfl (hne_a0_R2 b0 hb0 e0 (hM0 ▸ hMb0) e0 he0a0)
              rcases mem_insert.1 hM with hMS | hM; exact absurd rfl (hne_a0_R2 b0 hb0 fStar (hMS ▸ hMb0) fStar hfSa0)
              rcases mem_insert.1 hM with hMY | hM; rw [hMY]; exact hzw1 ▸ (hfY b0 hb0).2.2
              obtain ⟨b, hb, rfl⟩ := mem_image.1 hM
              exact absurd (hAnc_uniq _ (mem_thru.1 hMb0).1 b b0 (mem_filter.1 (mem_of_mem_erase hb)).1 (mem_filter.1 hb0).1
                (mem_thru.1 (hfLine b hb).1).2 (mem_thru.1 hMb0).2) (ne_of_mem_erase hb)
            by_cases hzc2 : z = c2
            · refine ⟨a0, mem_union_left _ ha0, fun M hM hMa0 => ?_⟩
              rcases mem_insert.1 hM with hM0 | hM; rw [hM0]; exact hzc2 ▸ hc2not_e0
              rcases mem_insert.1 hM with hMS | hM; rw [hMS]; exact hzc2 ▸ hc2notfS
              rcases mem_insert.1 hM with hMY | hM; exact absurd rfl (hne_a0_R2 b0 hb0 (fY b0) (hfY b0 hb0).1 (fY b0) (hMY ▸ hMa0))
              obtain ⟨b, hb, rfl⟩ := mem_image.1 hM
              exact absurd rfl (hne_a0_R2 b (mem_of_mem_erase hb) _ (hfLine b hb).1 _ hMa0)
            · have hzC3 : z ∈ C3 := mem_erase.2 ⟨hzc2, mem_erase.2 ⟨hzw1, hz⟩⟩
              let bz := (e.symm ⟨z, hzC3⟩).val
              have hbz : bz ∈ R2r := (e.symm ⟨z, hzC3⟩).property
              have hfbz : fcol bz = z := by simp only [fcol, dite_eq_left hbz]; exact congrArg Subtype.val (e.apply_symm_apply _)
              refine ⟨bz, mem_union_right _ (mem_of_mem_erase hbz), fun M hM hMbz => ?_⟩
              rcases mem_insert.1 hM with hM0 | hM; exact absurd rfl (hne_a0_R2 bz (mem_of_mem_erase hbz) e0 (hM0 ▸ hMbz) e0 he0a0)
              rcases mem_insert.1 hM with hMS | hM; exact absurd rfl (hne_a0_R2 bz (mem_of_mem_erase hbz) fStar (hMS ▸ hMbz) fStar hfSa0)
              rcases mem_insert.1 hM with hMY | hM
              · exact absurd (hAnc_uniq (fY b0) (mem_thru.1 (hfY b0 hb0).1).1 bz b0 (mem_filter.1 (mem_of_mem_erase hbz)).1 (mem_filter.1 hb0).1
                  (hMY ▸ (mem_thru.1 hMbz).2) (mem_thru.1 (hfY b0 hb0).1).2) (ne_of_mem_erase hbz)
              · obtain ⟨b, hb, rfl⟩ := mem_image.1 hM
                have hEqb := hAnc_uniq _ (mem_thru.1 hMbz).1 b bz (mem_filter.1 (mem_of_mem_erase hb)).1 (mem_filter.1 (mem_of_mem_erase hbz)).1
                  (mem_thru.1 (hfLine b hb).1).2 (mem_thru.1 hMbz).2
                rw [hEqb]; exact hfbz ▸ (hfLine bz hbz).2,
          fun M_av hav => absurd (havoid_ok M_av hav).2.2.1 (by omega)⟩
  · -- k ≥ 2 (2 ≤ k ≤ 4, r2 ≤ 5 - k): CYKELTRUC op w_0..w_{k-1} + Cfree voor R2!
    have hk_ge2 : 2 ≤ R3.card := by omega
    let k := R3.card
    let eR3 : Fin k ≃ ↥R3 := (R3.equivFin).symm
    let aOf (i : Fin k) : P := (eR3 i).val
    have haOf : ∀ i : Fin k, aOf i ∈ R3 := fun i => (eR3 i).property
    have haOf_inj : ∀ i j : Fin k, aOf i = aOf j → i = j := fun i j h => eR3.injective (Subtype.ext h)
    let eY0 (i : Fin k) : Line := Classical.choose (hr3_y0_line (aOf i) (haOf i))
    let wOf (i : Fin k) : P := Classical.choose (Classical.choose_spec (hr3_y0_line (aOf i) (haOf i))).2
    have heY0_spec : ∀ i : Fin k, eY0 i ∈ thru (Anc F L) (aOf i) ∧ wOf i ∈ Y5 ∧ eY0 i \ L = {y0, wOf i} := fun i => by
      have h1 := Classical.choose_spec (hr3_y0_line (aOf i) (haOf i))
      have h2 := Classical.choose_spec h1.2
      exact ⟨h1.1, h2.1, h2.2⟩
    have hwOf_inj : ∀ i j : Fin k, wOf i = wOf j → i = j := fun i j hEq => by
      have h1 := heY0_spec i; have h2 := heY0_spec j
      have hwj : wOf i ∈ eY0 j := by
        have hm := (mem_sdiff.1 (h2.2.2.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
        rw [← hEq] at hm; exact hm
      have hEqM : eY0 i = eY0 j := g.eq (mem_filter.1 (mem_thru.1 h1.1).1).1 (mem_filter.1 (mem_thru.1 h2.1).1).1
        (ne_of_mem_erase h1.2.1).symm (mem_sdiff.1 (h1.2.2.symm ▸ mem_insert_self _ _)).1
        (mem_sdiff.1 (h1.2.2.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
        (mem_sdiff.1 (h2.2.2.symm ▸ mem_insert_self _ _)).1 hwj
      exact haOf_inj i j (hAnc_uniq _ (mem_thru.1 h1.1).1 _ _ (mem_filter.1 (haOf i)).1 (mem_filter.1 (haOf j)).1
        (mem_thru.1 h1.1).2 (hEqM ▸ (mem_thru.1 h2.1).2))
    let nxt (i : Fin k) : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hnxt_ne : ∀ i : Fin k, nxt i ≠ i := fun i h => by
      have := congrArg Fin.val h; dsimp [nxt] at this
      by_cases hi : i.val + 1 < k
      · rw [Nat.mod_eq_of_lt hi] at this; omega
      · have hieq : i.val + 1 = k := by omega
        rw [hieq, Nat.mod_self] at this; omega
    have hnxt_bij : ∀ j : Fin k, ∃ i : Fin k, nxt i = j := fun j => by
      by_cases hj0 : j.val = 0
      · refine ⟨⟨k - 1, by omega⟩, Fin.ext ?_⟩; dsimp [nxt]; rw [show k - 1 + 1 = k by omega, Nat.mod_self, hj0]
      · refine ⟨⟨j.val - 1, by omega⟩, Fin.ext ?_⟩; dsimp [nxt]; rw [show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
    have hnxt_inj : ∀ i1 i2 : Fin k, nxt i1 = nxt i2 → i1 = i2 := fun i1 i2 h => by
      have hv := congrArg Fin.val h; dsimp [nxt] at hv
      apply Fin.ext
      by_cases h1 : i1.val + 1 < k <;> by_cases h2 : i2.val + 1 < k
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
      · have h2e : i2.val + 1 = k := by omega
        rw [Nat.mod_eq_of_lt h1, h2e, Nat.mod_self] at hv; omega
      · have h1e : i1.val + 1 = k := by omega
        rw [h1e, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
      · omega
    -- Voor elke i : Fin k: kies fCyc i ∈ (thru Anc (aOf i)).erase (eY0 i) disjunct van wOf (nxt i)!
    have hfCyc_ex : ∀ i : Fin k, ∃ f ∈ thru (Anc F L) (aOf i), f ≠ eY0 i ∧ wOf i ∉ f ∧ wOf (nxt i) ∉ f := fun i => by
      obtain ⟨_, _, hpd⟩ := s6_eq1_r3_partition g h6 hx0S (mem_filter.1 (haOf i)).1 (mem_filter.1 (haOf i)).2
      have h2rem : ((thru (Anc F L) (aOf i)).erase (eY0 i)).card = 2 := by
        rw [card_erase_of_mem (heY0_spec i).1]; have := (mem_filter.1 (haOf i)).2; unfold r at this; omega
      obtain ⟨g1, g2, hg12, hgEq⟩ := card_eq_two.1 h2rem
      have hg1a := mem_of_mem_erase (hgEq ▸ mem_insert_self _ _)
      have hg2a := mem_of_mem_erase (hgEq ▸ mem_insert_of_mem (mem_singleton_self _))
      have hg1ne := ne_of_mem_erase (hgEq ▸ mem_insert_self _ _)
      have hg2ne := ne_of_mem_erase (hgEq ▸ mem_insert_of_mem (mem_singleton_self _))
      have hw_not : ∀ g' ∈ thru (Anc F L) (aOf i), g' ≠ eY0 i → wOf i ∉ g' := fun g' hg' hne h =>
        disjoint_left.1 (show Disjoint (g' \ L) (eY0 i \ L) from hpd hg' (heY0_spec i).1 hne)
          (mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (heY0_spec i).2.1))).2⟩)
          ((heY0_spec i).2.2.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      by_cases h1 : wOf (nxt i) ∈ g1
      · refine ⟨g2, hg2a, hg2ne, hw_not g2 hg2a hg2ne, fun h2 => disjoint_left.1 (show Disjoint (g1 \ L) (g2 \ L) from hpd hg1a hg2a hg12)
          (mem_sdiff.2 ⟨h1, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (heY0_spec (nxt i)).2.1))).2⟩)
          (mem_sdiff.2 ⟨h2, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (heY0_spec (nxt i)).2.1))).2⟩)⟩
      · exact ⟨g1, hg1a, hg1ne, hw_not g1 hg1a hg1ne, h1⟩
    let fCyc (i : Fin k) : Line := Classical.choose (hfCyc_ex i)
    have hfCyc_spec : ∀ i : Fin k, fCyc i ∈ thru (Anc F L) (aOf i) ∧ fCyc i ≠ eY0 i ∧ wOf i ∉ fCyc i ∧ wOf (nxt i) ∉ fCyc i :=
      fun i => Classical.choose_spec (hfCyc_ex i)
    have hdisj_cyc : ∀ i : Fin k, Disjoint (fCyc i) (eY0 (nxt i)) := fun i => by
      rw [disjoint_left]; intro z hz1 hz2
      by_cases hzL : z ∈ L
      · have h1 := hAnc_uniq (fCyc i) (mem_thru.1 (hfCyc_spec i).1).1 z (aOf i) hzL (mem_filter.1 (haOf i)).1 hz1 (mem_thru.1 (hfCyc_spec i).1).2
        have h2 := hAnc_uniq (eY0 (nxt i)) (mem_thru.1 (heY0_spec (nxt i)).1).1 z (aOf (nxt i)) hzL (mem_filter.1 (haOf (nxt i))).1 hz2 (mem_thru.1 (heY0_spec (nxt i)).1).2
        exact hnxt_ne i (haOf_inj (nxt i) i (h2.symm.trans h1))
      · have hz2' : z ∈ ({y0, wOf (nxt i)} : Finset P) := (heY0_spec (nxt i)).2.2 ▸ mem_sdiff.2 ⟨hz2, hzL⟩
        rcases mem_insert.1 hz2' with rfl | h
        · obtain ⟨_, _, hpd⟩ := s6_eq1_r3_partition g h6 hx0S (mem_filter.1 (haOf i)).1 (mem_filter.1 (haOf i)).2
          exact disjoint_left.1 (show Disjoint (fCyc i \ L) (eY0 i \ L) from hpd (hfCyc_spec i).1 (heY0_spec i).1 (hfCyc_spec i).2.1)
            (mem_sdiff.2 ⟨hz1, hzL⟩) ((heY0_spec i).2.2.symm ▸ mem_insert_self _ _)
        · exact (hfCyc_spec i).2.2.2 ((mem_singleton.1 h) ▸ hz1)
    let Wset : Finset P := (univ : Finset (Fin k)).image wOf
    have hWsub : Wset ⊆ Y5 := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.1 hz; exact (heY0_spec i).2.1
    have hWcard : Wset.card = k := by
      rw [card_image_of_injective _ (fun i j h => hwOf_inj i j h), card_univ, Fintype.card_fin]
    let Cfree := Y5 \ Wset
    have hCfree_card : Cfree.card = 5 - k := by rw [card_sdiff_of_subset hWsub, hY5, hWcard]
    have hR2_le_Cf : R2.card ≤ Cfree.card := by have hk_eq : k = R3.card := rfl; omega
    -- Kies injectieve fcol : R2 → Cfree zodanig dat als avoidM = some M_av, het anker van M_av een kleur in M_av ∩ Cfree krijgt!
    have hfcol_ex : ∃ fcol : P → P, (∀ b ∈ R2, fcol b ∈ Cfree) ∧
        (∀ b1 ∈ R2, ∀ b2 ∈ R2, fcol b1 = fcol b2 → b1 = b2) ∧
        (∀ M_av, avoidM = some M_av → ∀ b ∈ R2, M_av ∈ thru (Anc F L) b → fcol b ∈ M_av) := by
      cases havoid : avoidM with
      | none =>
        obtain ⟨C2, hC2_sub, hC2_card⟩ := exists_subset_card_eq hR2_le_Cf
        let e : ↥R2 ≃ ↥C2 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hC2_card])
        refine ⟨fun b => if h : b ∈ R2 then (e ⟨b, h⟩).val else y0,
          fun b hb => by simp only [dite_eq_left hb]; exact hC2_sub (e ⟨b, hb⟩).property,
          fun b1 h1 b2 h2 hEq => by
            simp only [dite_eq_left h1, dite_eq_left h2] at hEq
            exact congrArg Subtype.val (e.injective (Subtype.ext hEq)),
          fun _ h => by simp at h⟩
      | some M_av =>
        obtain ⟨hMA, hy0not, hk2, hr23, _, hdisjW⟩ := havoid_ok M_av havoid
        have hMav_sub : M_av \ L ⊆ Cfree := fun z hz => by
          have hzY5 : z ∈ Y5 := mem_erase.2 ⟨fun h => hy0not (h ▸ (mem_sdiff.1 hz).1), s6_eq1_anc_sub_Y g h6 hx0S hMA hz⟩
          refine mem_sdiff.2 ⟨hzY5, fun hzW => ?_⟩
          obtain ⟨i, _, rfl⟩ := mem_image.1 hzW
          exact disjoint_left.1 (hdisjW (aOf i) (haOf i) (eY0 i) (heY0_spec i).1 (mem_sdiff.1 ((heY0_spec i).2.2.symm ▸ mem_insert_self _ _)).1)
            ((heY0_spec i).2.2.symm ▸ mem_insert_of_mem (mem_singleton_self _)) hz
        obtain ⟨cav, hcavML⟩ := card_pos.1 (by have := two_sdiff g (mem_union_left _ hMA); omega : 0 < (M_av \ L).card)
        have hcavCf : cav ∈ Cfree := hMav_sub hcavML
        by_cases hexB : ∃ b_av ∈ R2, M_av ∈ thru (Anc F L) b_av
        · obtain ⟨b_av, hb_av, hMbav⟩ := hexB
          have hcard2 : (R2.erase b_av).card = (Cfree.erase cav).card := by
            rw [card_erase_of_mem hb_av, hr23, card_erase_of_mem hcavCf, hCfree_card, show k = 2 from hk2]
          let e : ↥(R2.erase b_av) ≃ ↥(Cfree.erase cav) := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard2])
          let fcol (b : P) : P := if b = b_av then cav else if h : b ∈ R2.erase b_av then (e ⟨b, h⟩).val else y0
          refine ⟨fcol, fun b hb => by
              by_cases hbb : b = b_av; · simp [fcol, hbb, hcavCf]
              · have hb' : b ∈ R2.erase b_av := mem_erase.2 ⟨hbb, hb⟩
                simp only [fcol, ite_eq_right hbb, dite_eq_left hb']; exact mem_of_mem_erase (e ⟨b, hb'⟩).property,
            fun b1 h1 b2 h2 hEq => by
              by_cases h1e : b1 = b_av <;> by_cases h2e : b2 = b_av
              · exact h1e.trans h2e.symm
              · have h2' : b2 ∈ R2.erase b_av := mem_erase.2 ⟨h2e, h2⟩
                simp only [fcol, ite_eq_left h1e, ite_eq_right h2e, dite_eq_left h2'] at hEq
                exact absurd hEq.symm (ne_of_mem_erase (e ⟨b2, h2'⟩).property)
              · have h1' : b1 ∈ R2.erase b_av := mem_erase.2 ⟨h1e, h1⟩
                simp only [fcol, ite_eq_right h1e, dite_eq_left h1', ite_eq_left h2e] at hEq
                exact absurd hEq (ne_of_mem_erase (e ⟨b1, h1'⟩).property)
              · have h1' : b1 ∈ R2.erase b_av := mem_erase.2 ⟨h1e, h1⟩
                have h2' : b2 ∈ R2.erase b_av := mem_erase.2 ⟨h2e, h2⟩
                simp only [fcol, ite_eq_right h1e, dite_eq_left h1', ite_eq_right h2e, dite_eq_left h2'] at hEq
                exact congrArg Subtype.val (e.injective (Subtype.ext hEq)),
            fun M' hM' b hb hMb => by
              have hEqM : M' = M_av := Option.some.inj hM'.symm; rw [hEqM] at hMb ⊢
              have hbb : b = b_av := hAnc_uniq M_av hMA b b_av (mem_filter.1 hb).1 (mem_filter.1 hb_av).1
                (mem_thru.1 hMb).2 (mem_thru.1 hMbav).2
              simp only [fcol, ite_eq_left hbb]; exact (mem_sdiff.1 hcavML).1⟩
        · push Not at hexB
          have hcard3 : R2.card = Cfree.card := by rw [hr23, hCfree_card, show k = 2 from hk2]
          let e : ↥R2 ≃ ↥Cfree := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard3])
          refine ⟨fun b => if h : b ∈ R2 then (e ⟨b, h⟩).val else y0,
            fun b hb => by simp only [dite_eq_left hb]; exact (e ⟨b, hb⟩).property,
            fun b1 h1 b2 h2 hEq => by
              simp only [dite_eq_left h1, dite_eq_left h2] at hEq
              exact congrArg Subtype.val (e.injective (Subtype.ext hEq)),
            fun M' hM' b hb hMb => absurd (Option.some.inj hM'.symm ▸ hMb) (hexB b hb)⟩
    obtain ⟨fcol, hfmem, hfinj, hfav⟩ := hfcol_ex
    obtain ⟨fLine, hfLine⟩ := hassign_R2 R2 Cfree (Subset.refl _) sdiff_subset hR2_le_Cf fcol hfmem hfinj
    have hfL_inj : ∀ b1 ∈ R2, ∀ b2 ∈ R2, fLine b1 = fLine b2 → b1 = b2 := fun b1 h1 b2 h2 hEq =>
      hAnc_uniq _ (mem_thru.1 (hfLine b1 h1).1).1 b1 b2 (mem_filter.1 h1).1 (mem_filter.1 h2).1
        (mem_thru.1 (hfLine b1 h1).1).2 (hEq ▸ (mem_thru.1 (hfLine b2 h2).1).2)
    have heY0_inj : ∀ i j : Fin k, eY0 i = eY0 j → i = j := fun i j hEq =>
      haOf_inj i j (hAnc_uniq _ (mem_thru.1 (heY0_spec i).1).1 _ _ (mem_filter.1 (haOf i)).1 (mem_filter.1 (haOf j)).1
        (mem_thru.1 (heY0_spec i).1).2 (hEq ▸ (mem_thru.1 (heY0_spec j).1).2))
    have hfCyc_inj : ∀ i j : Fin k, fCyc i = fCyc j → i = j := fun i j hEq =>
      haOf_inj i j (hAnc_uniq _ (mem_thru.1 (hfCyc_spec i).1).1 _ _ (mem_filter.1 (haOf i)).1 (mem_filter.1 (haOf j)).1
        (mem_thru.1 (hfCyc_spec i).1).2 (hEq ▸ (mem_thru.1 (hfCyc_spec j).1).2))
    have heY0_ne_fCyc : ∀ i j : Fin k, eY0 i ≠ fCyc j := fun i j hEq => by
      have hij : i = j := haOf_inj i j (hAnc_uniq _ (mem_thru.1 (heY0_spec i).1).1 _ _ (mem_filter.1 (haOf i)).1 (mem_filter.1 (haOf j)).1
        (mem_thru.1 (heY0_spec i).1).2 (hEq ▸ (mem_thru.1 (hfCyc_spec j).1).2))
      exact (hfCyc_spec j).2.1 (hij ▸ hEq.symm)
    have hR3_ne_R2 : ∀ (i : Fin k) (M : Line), M ∈ thru (Anc F L) (aOf i) → ∀ b ∈ R2, M ≠ fLine b := fun i M hMi b hb hEq => by
      have hab := hAnc_uniq M (mem_thru.1 hMi).1 (aOf i) b (mem_filter.1 (haOf i)).1 (mem_filter.1 hb).1
        (mem_thru.1 hMi).2 (hEq ▸ (mem_thru.1 (hfLine b hb).1).2)
      exact disjoint_left.1 hR32_disj (haOf i) (hab ▸ hb)
    let Ccp : Finset Line := ((univ : Finset (Fin k)).image eY0) ∪ ((univ : Finset (Fin k)).image fCyc) ∪ (R2.image fLine)
    let cpCol (M : Line) : P :=
      if h1 : ∃ i : Fin k, M = eY0 (nxt i) then wOf (Classical.choose h1)
      else if h2 : ∃ i : Fin k, M = fCyc i then wOf (Classical.choose h2)
      else if h3 : ∃ b ∈ R2, M = fLine b then fcol (Classical.choose h3)
      else y0
    have hc_eY0 : ∀ i : Fin k, cpCol (eY0 (nxt i)) = wOf i := fun i => by
      have hex : ∃ j : Fin k, eY0 (nxt i) = eY0 (nxt j) := ⟨i, rfl⟩
      simp only [cpCol, dite_eq_left hex]
      rw [hnxt_inj _ i (heY0_inj _ _ (Classical.choose_spec hex).symm)]
    have hc_fCyc : ∀ i : Fin k, cpCol (fCyc i) = wOf i := fun i => by
      have hnot1 : ¬ (∃ j : Fin k, fCyc i = eY0 (nxt j)) := fun ⟨j, h⟩ => heY0_ne_fCyc (nxt j) i h.symm
      have hex : ∃ j : Fin k, fCyc i = fCyc j := ⟨i, rfl⟩
      simp only [cpCol, dite_eq_right hnot1, dite_eq_left hex]
      rw [hfCyc_inj _ i (Classical.choose_spec hex).symm]
    have hc_fLine : ∀ b ∈ R2, cpCol (fLine b) = fcol b := fun b hb => by
      have hnot1 : ¬ (∃ j : Fin k, fLine b = eY0 (nxt j)) := fun ⟨j, h⟩ => hR3_ne_R2 (nxt j) _ (heY0_spec (nxt j)).1 b hb h.symm
      have hnot2 : ¬ (∃ j : Fin k, fLine b = fCyc j) := fun ⟨j, h⟩ => hR3_ne_R2 j _ (hfCyc_spec j).1 b hb h.symm
      have hex : ∃ b' ∈ R2, fLine b = fLine b' := ⟨b, hb, rfl⟩
      simp only [cpCol, dite_eq_right hnot1, dite_eq_right hnot2, dite_eq_left hex]
      rw [hfL_inj _ (Classical.choose_spec hex).1 b hb (Classical.choose_spec hex).2.symm]
    have hCcp_cases : ∀ M ∈ Ccp, (∃ i : Fin k, M = eY0 (nxt i)) ∨ (∃ i : Fin k, M = fCyc i) ∨ (∃ b ∈ R2, M = fLine b) := fun M hM => by
      rcases mem_union.1 hM with h12 | h3
      · rcases mem_union.1 h12 with h1 | h2
        · obtain ⟨j, _, rfl⟩ := mem_image.1 h1; obtain ⟨i, rfl⟩ := hnxt_bij j; exact Or.inl ⟨i, rfl⟩
        · obtain ⟨i, _, rfl⟩ := mem_image.1 h2; exact Or.inr (Or.inl ⟨i, rfl⟩)
      · obtain ⟨b, hb, rfl⟩ := mem_image.1 h3; exact Or.inr (Or.inr ⟨b, hb, rfl⟩)
    refine ⟨Ccp, cpCol,
      fun M hM => by
        rcases hCcp_cases M hM with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨b, hb, rfl⟩
        · exact (mem_thru.1 (heY0_spec (nxt i)).1).1
        · exact (mem_thru.1 (hfCyc_spec i).1).1
        · exact (mem_thru.1 (hfLine b hb).1).1,
      fun M hM => by
        rcases hCcp_cases M hM with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨b, hb, rfl⟩
        · rw [hc_eY0 i]; refine ⟨(heY0_spec i).2.1, fun h => ?_⟩
          have hw : wOf i ∈ ({y0, wOf (nxt i)} : Finset P) := (heY0_spec (nxt i)).2.2 ▸
            mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (heY0_spec i).2.1))).2⟩
          rcases mem_insert.1 hw with h' | h'
          · exact ne_of_mem_erase (heY0_spec i).2.1 h'
          · exact hnxt_ne i (hwOf_inj (nxt i) i (mem_singleton.1 h').symm)
        · rw [hc_fCyc i]; exact ⟨(heY0_spec i).2.1, (hfCyc_spec i).2.2.1⟩
        · rw [hc_fLine b hb]; exact ⟨(mem_sdiff.1 (hfmem b hb)).1, (hfLine b hb).2⟩,
      fun M hM N hN hne hEq => by
        rcases hCcp_cases M hM with ⟨im, rfl⟩ | ⟨im, rfl⟩ | ⟨bm, hbm, rfl⟩ <;>
          rcases hCcp_cases N hN with ⟨in', rfl⟩ | ⟨in', rfl⟩ | ⟨bn, hbn, rfl⟩
        · rw [hc_eY0, hc_eY0] at hEq; exact absurd (congrArg (fun j => eY0 (nxt j)) (hwOf_inj im in' hEq)) hne
        · rw [hc_eY0, hc_fCyc] at hEq; have := hwOf_inj im in' hEq; subst this; exact (hdisj_cyc im).symm
        · rw [hc_eY0, hc_fLine bn hbn] at hEq; exact absurd (mem_image.2 ⟨im, mem_univ _, hEq⟩) (mem_sdiff.1 (hfmem bn hbn)).2
        · rw [hc_fCyc, hc_eY0] at hEq; have := hwOf_inj im in' hEq; subst this; exact hdisj_cyc im
        · rw [hc_fCyc, hc_fCyc] at hEq; exact absurd (congrArg fCyc (hwOf_inj im in' hEq)) hne
        · rw [hc_fCyc, hc_fLine bn hbn] at hEq; exact absurd (mem_image.2 ⟨im, mem_univ _, hEq⟩) (mem_sdiff.1 (hfmem bn hbn)).2
        · rw [hc_fLine bm hbm, hc_eY0] at hEq; exact absurd (mem_image.2 ⟨in', mem_univ _, hEq.symm⟩) (mem_sdiff.1 (hfmem bm hbm)).2
        · rw [hc_fLine bm hbm, hc_fCyc] at hEq; exact absurd (mem_image.2 ⟨in', mem_univ _, hEq.symm⟩) (mem_sdiff.1 (hfmem bm hbm)).2
        · rw [hc_fLine bm hbm, hc_fLine bn hbn] at hEq; exact absurd (congrArg fLine (hfinj bm hbm bn hbn hEq)) hne,
      fun a ha => by
        let i : Fin k := eR3.symm ⟨a, ha⟩
        have hai : aOf i = a := congrArg Subtype.val (eR3.apply_symm_apply ⟨a, ha⟩)
        have hEq2 : Ccp ∩ thru (Anc F L) a = {eY0 i, fCyc i} := by
          ext M; simp only [mem_inter, mem_insert, mem_singleton]; constructor
          · rintro ⟨hMC, hMa⟩
            rcases hCcp_cases M hMC with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨b, hb, rfl⟩
            · have hj := haOf_inj (nxt j) i (hAnc_uniq _ (mem_thru.1 hMa).1 _ _ (mem_filter.1 (haOf (nxt j))).1 (mem_filter.1 (haOf i)).1
                (mem_thru.1 (heY0_spec (nxt j)).1).2 (hai ▸ (mem_thru.1 hMa).2))
              exact Or.inl (congrArg eY0 hj)
            · have hj := haOf_inj j i (hAnc_uniq _ (mem_thru.1 hMa).1 _ _ (mem_filter.1 (haOf j)).1 (mem_filter.1 (haOf i)).1
                (mem_thru.1 (hfCyc_spec j).1).2 (hai ▸ (mem_thru.1 hMa).2))
              exact Or.inr (congrArg fCyc hj)
            · exact absurd rfl (hR3_ne_R2 i (fLine b) (hai.symm ▸ hMa) b hb)
          · rintro (rfl | rfl)
            · exact ⟨mem_union_left _ (mem_union_left _ (mem_image.2 ⟨i, mem_univ _, rfl⟩)), hai ▸ (heY0_spec i).1⟩
            · exact ⟨mem_union_left _ (mem_union_right _ (mem_image.2 ⟨i, mem_univ _, rfl⟩)), hai ▸ (hfCyc_spec i).1⟩
        rw [hEq2, card_pair (hfCyc_spec i).2.1.symm],
      fun b hb => by
        have hEq1 : Ccp ∩ thru (Anc F L) b = {fLine b} := by
          ext M; simp only [mem_inter, mem_singleton]; constructor
          · rintro ⟨hMC, hMb⟩
            rcases hCcp_cases M hMC with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨b', hb', rfl⟩
            · exfalso; have := hAnc_uniq _ (mem_thru.1 hMb).1 (aOf (nxt j)) b (mem_filter.1 (haOf (nxt j))).1 (mem_filter.1 hb).1
                (mem_thru.1 (heY0_spec (nxt j)).1).2 (mem_thru.1 hMb).2
              exact disjoint_left.1 hR32_disj (haOf (nxt j)) (this ▸ hb)
            · exfalso; have := hAnc_uniq _ (mem_thru.1 hMb).1 (aOf j) b (mem_filter.1 (haOf j)).1 (mem_filter.1 hb).1
                (mem_thru.1 (hfCyc_spec j).1).2 (mem_thru.1 hMb).2
              exact disjoint_left.1 hR32_disj (haOf j) (this ▸ hb)
            · rw [hAnc_uniq _ (mem_thru.1 hMb).1 b' b (mem_filter.1 hb').1 (mem_filter.1 hb).1
                (mem_thru.1 (hfLine b' hb').1).2 (mem_thru.1 hMb).2]
          · rintro rfl; exact ⟨mem_union_right _ (mem_image.2 ⟨b, hb, rfl⟩), (hfLine b hb).1⟩
        rw [hEq1, card_singleton],
      fun z hz => by
        by_cases hsum_lt5 : k + R2.card ≤ 4
        · have hle : (Ccp.filter (fun M => z ∈ M)).card ≤ (R3 ∪ R2).card := by
            refine countVia (Ccp.filter (fun M => z ∈ M)) (R3 ∪ R2) (fun M a => M ∈ thru (Anc F L) a) ?_ ?_
            · intro M hM
              rcases hCcp_cases M (mem_filter.1 hM).1 with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨b, hb, rfl⟩
              · exact ⟨aOf (nxt i), mem_union_left _ (haOf (nxt i)), (heY0_spec (nxt i)).1⟩
              · exact ⟨aOf i, mem_union_left _ (haOf i), (hfCyc_spec i).1⟩
              · exact ⟨b, mem_union_right _ hb, (hfLine b hb).1⟩
            · intro M1 h1 M2 h2 a ha hMa1 hMa2; by_contra hne
              have haL : a ∈ L := by rcases mem_union.1 ha with h | h <;> exact (mem_filter.1 h).1
              exact hdiff_anc_Y M1 (mem_thru.1 hMa1).1 M2 (mem_thru.1 hMa2).1 hne z (mem_of_mem_erase hz)
                (mem_filter.1 h1).2 (mem_filter.1 h2).2 a haL (mem_thru.1 hMa1).2 (mem_thru.1 hMa2).2
          rw [card_union_of_disjoint hR32_disj] at hle; omega
        · have hsum5 : k + R2.card = 5 := by dsimp only [k]; omega
          refine hdeg_of_miss Ccp z
            (fun M hM => by
              rcases hCcp_cases M hM with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨b, hb, rfl⟩
              · exact ⟨aOf (nxt i), mem_union_left _ (haOf (nxt i)), (heY0_spec (nxt i)).1⟩
              · exact ⟨aOf i, mem_union_left _ (haOf i), (hfCyc_spec i).1⟩
              · exact ⟨b, mem_union_right _ hb, (hfLine b hb).1⟩)
            (fun M hM N hN hne hzM hzN a haL haM haN => by
              have hMA : M ∈ Anc F L := by
                rcases hCcp_cases M hM with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨b, hb, rfl⟩
                · exact (mem_thru.1 (heY0_spec (nxt i)).1).1
                · exact (mem_thru.1 (hfCyc_spec i).1).1
                · exact (mem_thru.1 (hfLine b hb).1).1
              have hNA : N ∈ Anc F L := by
                rcases hCcp_cases N hN with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨b, hb, rfl⟩
                · exact (mem_thru.1 (heY0_spec (nxt i)).1).1
                · exact (mem_thru.1 (hfCyc_spec i).1).1
                · exact (mem_thru.1 (hfLine b hb).1).1
              exact hdiff_anc_Y M hMA N hNA hne z (mem_of_mem_erase hz) hzM hzN a haL haM haN) ?_
          by_cases hzW : z ∈ Wset
          · obtain ⟨j, _, rfl⟩ := mem_image.1 hzW
            obtain ⟨i, hiEq⟩ := hnxt_bij j
            refine ⟨aOf i, mem_union_left _ (haOf i), fun M hMC hMi => ?_⟩
            rcases hCcp_cases M hMC with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨b, hb, rfl⟩
            · have hm : nxt m = i := haOf_inj (nxt m) i (hAnc_uniq _ (mem_thru.1 hMi).1 _ _ (mem_filter.1 (haOf (nxt m))).1 (mem_filter.1 (haOf i)).1
                (mem_thru.1 (heY0_spec (nxt m)).1).2 (mem_thru.1 hMi).2)
              rw [hm]; intro h
              have hwj : wOf j ∈ ({y0, wOf i} : Finset P) := (heY0_spec i).2.2 ▸
                mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (heY0_spec j).2.1))).2⟩
              rcases mem_insert.1 hwj with h' | h'
              · exact ne_of_mem_erase (heY0_spec j).2.1 h'
              · exact hnxt_ne i (hiEq.trans (hwOf_inj j i (mem_singleton.1 h')))
            · have hm : m = i := haOf_inj m i (hAnc_uniq _ (mem_thru.1 hMi).1 _ _ (mem_filter.1 (haOf m)).1 (mem_filter.1 (haOf i)).1
                (mem_thru.1 (hfCyc_spec m).1).2 (mem_thru.1 hMi).2)
              rw [hm, ← hiEq]; exact (hfCyc_spec i).2.2.2
            · exact absurd rfl (hR3_ne_R2 i (fLine b) hMi b hb)
          · have hzCf : z ∈ Cfree := mem_sdiff.2 ⟨hz, hzW⟩
            have hEqImg : R2.image fcol = Cfree := eq_of_subset_of_card_le
              (fun x hx => by obtain ⟨b, hb, rfl⟩ := mem_image.1 hx; exact hfmem b hb)
              (by rw [card_image_of_injOn (fun b1 h1 b2 h2 h => hfinj b1 h1 b2 h2 h), hCfree_card]; omega)
            obtain ⟨bz, hbz, hfbz⟩ := mem_image.1 (hEqImg.symm ▸ hzCf)
            refine ⟨bz, mem_union_right _ hbz, fun M hMC hMbz => ?_⟩
            rcases hCcp_cases M hMC with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨b, hb, rfl⟩
            · exfalso; have := hAnc_uniq _ (mem_thru.1 hMbz).1 (aOf (nxt m)) bz (mem_filter.1 (haOf (nxt m))).1 (mem_filter.1 hbz).1
                (mem_thru.1 (heY0_spec (nxt m)).1).2 (mem_thru.1 hMbz).2
              exact disjoint_left.1 hR32_disj (haOf (nxt m)) (this ▸ hbz)
            · exfalso; have := hAnc_uniq _ (mem_thru.1 hMbz).1 (aOf m) bz (mem_filter.1 (haOf m)).1 (mem_filter.1 hbz).1
                (mem_thru.1 (hfCyc_spec m).1).2 (mem_thru.1 hMbz).2
              exact disjoint_left.1 hR32_disj (haOf m) (this ▸ hbz)
            · have hbbz := hAnc_uniq _ (mem_thru.1 hMbz).1 b bz (mem_filter.1 hb).1 (mem_filter.1 hbz).1
                (mem_thru.1 (hfLine b hb).1).2 (mem_thru.1 hMbz).2
              rw [hbbz]; exact hfbz ▸ (hfLine bz hbz).2,
      fun M_av hav hMavC => by
        obtain ⟨hMA, hy0not, _, _, hnotR3, _⟩ := havoid_ok M_av hav
        rcases hCcp_cases M_av hMavC with ⟨i, hEq⟩ | ⟨i, hEq⟩ | ⟨b, hb, hEq⟩
        · exact hy0not (hEq ▸ (mem_sdiff.1 ((heY0_spec (nxt i)).2.2.symm ▸ mem_insert_self _ _)).1)
        · exact hnotR3 (aOf i) (haOf i) (hEq ▸ (hfCyc_spec i).1)
        · exact (hfLine b hb).2 (hEq ▸ hfav M_av hav b hb (hEq ▸ (hfLine b hb).1))⟩

/-! ## 4. Gesloten kopieplan voor `|R3| + |R2| = 6` (`u = 0`, `|R3| ≤ 3`) -/

private theorem s6_eq1_copy_eq6_k0 {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {x0 : P} (hx0S : x0 ∈ S6 F L)
    (y0 : P) (hy0Y : y0 ∈ (univ \ L).erase x0)
    (hR3_0 : (L.filter (fun a => r F L a = 3)).card = 0)
    (hR2_6 : (L.filter (fun a => r F L a = 2)).card = 6) :
    let Y := (univ \ L).erase x0
    let R3 := L.filter (fun a => r F L a = 3)
    let R2 := L.filter (fun a => r F L a = 2)
    ∃ (Ccp : Finset Line) (cpCol : Line → P),
      Ccp ⊆ Anc F L ∧
      (∀ M ∈ Ccp, cpCol M ∈ Y.erase y0 ∧ cpCol M ∉ M) ∧
      (∀ M ∈ Ccp, ∀ N ∈ Ccp, M ≠ N → cpCol M = cpCol N → Disjoint M N) ∧
      (∀ a ∈ R3, (Ccp ∩ thru (Anc F L) a).card = 2) ∧
      (∀ b ∈ R2, (Ccp ∩ thru (Anc F L) b).card = 1) := by
  classical
  let Y := (univ \ L).erase x0
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem ((filter_subset _ _) hx0S), card_outside_seven h6]
  let Y5 := Y.erase y0
  have hY5 : Y5.card = 5 := by rw [card_erase_of_mem hy0Y, hY6]
  let R3 := L.filter (fun a => r F L a = 3)
  let R2 := L.filter (fun a => r F L a = 2)
  change R3.card = 0 at hR3_0
  change R2.card = 6 at hR2_6
  have hR2_eqL : R2 = L := eq_of_subset_of_card_le (filter_subset _ _) (by rw [hR2_6, h6])
  have hAnc12 : (Anc F L).card = 12 := by
    rw [← s6_eq1_sum_r_eq_anc g hL]
    have hc : ∑ a ∈ L, r F L a = ∑ _a ∈ L, 2 := sum_congr rfl fun a ha => by
      have haR2 : a ∈ R2 := hR2_eqL.symm ▸ ha; exact (mem_filter.1 haR2).2
    rw [hc, sum_const, h6]; rfl
  have hAnc_uniq : ∀ M ∈ Anc F L, ∀ a b : P, a ∈ L → b ∈ L → a ∈ M → b ∈ M → a = b := fun M hMA a b haL hbL haM hbM => by
    by_contra hne; exact (mem_filter.1 hMA).2.1 (g.eq (mem_filter.1 hMA).1 hL hne haM hbM haL hbL)
  have hAnc_anc : ∀ M ∈ Anc F L, ∃ b ∈ R2, M ∈ thru (Anc F L) b := fun M hMA => by
    obtain ⟨b, hbM, hbL⟩ := not_disjoint_iff.1 (mem_filter.1 hMA).2.2.1
    exact ⟨b, hR2_eqL.symm ▸ hbL, mem_thru.2 ⟨hMA, hbM⟩⟩
  have hsum15 := s6_eq1_anc_card_le15 g h6 hx0S
  -- Vind twee disjuncte 2-lijnen e1 ∈ b1, e2 ∈ b2 (b1 ≠ b2) in Anc!
  have hex_pair2 : ∃ b1 ∈ R2, ∃ b2 ∈ R2, b1 ≠ b2 ∧ ∃ e1 ∈ thru (Anc F L) b1, ∃ e2 ∈ thru (Anc F L) b2,
      (e1 \ L).card = 2 ∧ (e2 \ L).card = 2 ∧ Disjoint e1 e2 := by
    by_cases hall2 : ∀ M ∈ Anc F L, (M \ L).card = 2
    · obtain ⟨e1, he1A⟩ := card_pos.1 (by omega : 0 < (Anc F L).card)
      obtain ⟨b1, hb1, he1b1⟩ := hAnc_anc e1 he1A
      obtain ⟨p, q, hpq, he1Eq⟩ := card_eq_two.1 (hall2 e1 he1A)
      have hpY := s6_eq1_anc_sub_Y g h6 hx0S he1A (he1Eq.symm ▸ mem_insert_self _ _)
      have hqY := s6_eq1_anc_sub_Y g h6 hx0S he1A (he1Eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      have hthru_le : ∀ x ∈ Y, x ∈ e1 → ((thru (Anc F L) x).erase e1).card ≤ 4 := fun x hx hxe1 => by
        have hpd : (((thru (Anc F L) x).erase e1) : Set Line).PairwiseDisjoint (fun M => (M \ L).erase x) := by
          intro M hM N hN hne; rw [Function.onFun, disjoint_left]; intro z hz1 hz2
          exact hne (g.eq (mem_filter.1 (mem_thru.1 (mem_of_mem_erase hM)).1).1
            (mem_filter.1 (mem_thru.1 (mem_of_mem_erase hN)).1).1 (ne_of_mem_erase hz1).symm
            (mem_thru.1 (mem_of_mem_erase hM)).2 (mem_sdiff.1 (mem_of_mem_erase hz1)).1
            (mem_thru.1 (mem_of_mem_erase hN)).2 (mem_sdiff.1 (mem_of_mem_erase hz2)).1)
        have hsub : ((thru (Anc F L) x).erase e1).biUnion (fun M => (M \ L).erase x) ⊆ Y \ (e1 \ L) := fun z hz => by
          obtain ⟨M, hM, hzM⟩ := mem_biUnion.1 hz
          refine mem_sdiff.2 ⟨s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 (mem_of_mem_erase hM)).1 (mem_of_mem_erase hzM), fun hze => ?_⟩
          exact ne_of_mem_erase hM (g.eq (mem_filter.1 (mem_thru.1 (mem_of_mem_erase hM)).1).1 (mem_filter.1 he1A).1
            (ne_of_mem_erase hzM).symm (mem_thru.1 (mem_of_mem_erase hM)).2 (mem_sdiff.1 (mem_of_mem_erase hzM)).1 hxe1 (mem_sdiff.1 hze).1)
        have hlow : ((thru (Anc F L) x).erase e1).card ≤ (((thru (Anc F L) x).erase e1).biUnion (fun M => (M \ L).erase x)).card := by
          rw [card_biUnion hpd]
          have hs := card_nsmul_le_sum ((thru (Anc F L) x).erase e1) (fun M => ((M \ L).erase x).card) 1 fun M hM => by
            have h2 := two_sdiff g (mem_union_left _ (mem_thru.1 (mem_of_mem_erase hM)).1)
            rw [card_erase_of_mem (mem_sdiff.2 ⟨(mem_thru.1 (mem_of_mem_erase hM)).2, (mem_sdiff.1 (mem_of_mem_erase hx)).2⟩)]; omega
          change _ * 1 ≤ _ at hs; omega
        have hup : (Y \ (e1 \ L)).card = 4 := by rw [card_sdiff_of_subset (s6_eq1_anc_sub_Y g h6 hx0S he1A), hY6, hall2 e1 he1A]
        exact hlow.trans ((card_le_card hsub).trans_eq hup)
      have hbad_le10 : (thru (Anc F L) b1 ∪ (thru (Anc F L) p).erase e1 ∪ (thru (Anc F L) q).erase e1).card ≤ 10 := by
        have h1 : (thru (Anc F L) b1).card = 2 := (mem_filter.1 hb1).2
        have h2 := hthru_le p hpY (mem_sdiff.1 (he1Eq.symm ▸ mem_insert_self _ _)).1
        have h3 := hthru_le q hqY (mem_sdiff.1 (he1Eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
        exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (le_of_eq h1) h2)) h3)
      obtain ⟨e2, he2S⟩ := card_pos.1 (by
        have := card_sdiff_add_card_inter (Anc F L) (thru (Anc F L) b1 ∪ (thru (Anc F L) p).erase e1 ∪ (thru (Anc F L) q).erase e1)
        have := card_le_card (inter_subset_right (s₁ := Anc F L) (s₂ := thru (Anc F L) b1 ∪ (thru (Anc F L) p).erase e1 ∪ (thru (Anc F L) q).erase e1))
        omega : 0 < (Anc F L \ (thru (Anc F L) b1 ∪ (thru (Anc F L) p).erase e1 ∪ (thru (Anc F L) q).erase e1)).card)
      obtain ⟨he2A, he2not⟩ := mem_sdiff.1 he2S
      obtain ⟨b2, hb2, he2b2⟩ := hAnc_anc e2 he2A
      have hb12 : b1 ≠ b2 := fun h => he2not (mem_union_left _ (mem_union_left _ (h ▸ he2b2)))
      have he2ne1 : e2 ≠ e1 := fun h => he2not (mem_union_left _ (mem_union_left _ (h ▸ he1b1)))
      have hpnot : p ∉ e2 := fun hp2 => he2not (mem_union_left _ (mem_union_right _ (mem_erase.2 ⟨he2ne1, mem_thru.2 ⟨he2A, hp2⟩⟩)))
      have hqnot : q ∉ e2 := fun hq2 => he2not (mem_union_right _ (mem_erase.2 ⟨he2ne1, mem_thru.2 ⟨he2A, hq2⟩⟩))
      refine ⟨b1, hb1, b2, hb2, hb12, e1, he1b1, e2, he2b2, hall2 e1 he1A, hall2 e2 he2A, ?_⟩
      rw [disjoint_left]; intro z hz1 hz2
      by_cases hzL : z ∈ L
      · exact hb12 ((hAnc_uniq e1 he1A z b1 hzL (mem_filter.1 hb1).1 hz1 (mem_thru.1 he1b1).2).symm.trans
          (hAnc_uniq e2 he2A z b2 hzL (mem_filter.1 hb2).1 hz2 (mem_thru.1 he2b2).2))
      · have hz1' : z ∈ ({p, q} : Finset P) := he1Eq ▸ mem_sdiff.2 ⟨hz1, hzL⟩
        rcases mem_insert.1 hz1' with rfl | h; exact hpnot hz2; exact hqnot ((mem_singleton.1 h) ▸ hz2)
    · -- Er is een lijn T3 ∈ Anc met |T3 \ L| ≥ 3 ⇒ |T3 \ L| = 3, alle andere 11 lijnen in Anc zijn 2-lijnen,
      -- en minstens 14 paren van Y liggen in Anc (max 1 paar ontbreekt)!
      push Not at hall2
      obtain ⟨T3, hT3A, hT3ne2⟩ := hall2
      have hT3_ge3 : 3 ≤ (T3 \ L).card := by have := two_sdiff g (mem_union_left _ hT3A); omega
      have hrest_ge11 : 11 ≤ ∑ M ∈ (Anc F L).erase T3, (M \ L).card.choose 2 := by
        have hs := card_nsmul_le_sum ((Anc F L).erase T3) (fun M => (M \ L).card.choose 2) 1 fun M hM => by
          have h2 := two_sdiff g (mem_union_left _ (mem_of_mem_erase hM))
          have := Nat.choose_le_choose 2 h2; simpa using this
        change ((Anc F L).erase T3).card * 1 ≤ _ at hs; rw [card_erase_of_mem hT3A, hAnc12] at hs; omega
      have hT3_ch : (T3 \ L).card.choose 2 ≤ 4 := by rw [← add_sum_erase _ _ hT3A] at hsum15; omega
      have hT3_3 : (T3 \ L).card = 3 := by
        by_contra hne
        have h4 : 4 ≤ (T3 \ L).card := by omega
        have := Nat.choose_le_choose 2 h4; change 6 ≤ (T3 \ L).card.choose 2 at this; omega
      have hother_2 : ∀ M ∈ (Anc F L).erase T3, (M \ L).card = 2 := fun M hM => by
        have hge2 := two_sdiff g (mem_union_left _ (mem_of_mem_erase hM))
        by_contra hne
        have hge3 : 3 ≤ (M \ L).card := by omega
        have hM3 : 3 ≤ (M \ L).card.choose 2 := by have := Nat.choose_le_choose 2 hge3; simpa using this
        have hrest2 : 10 ≤ ∑ N ∈ ((Anc F L).erase T3).erase M, (N \ L).card.choose 2 := by
          have hs := card_nsmul_le_sum (((Anc F L).erase T3).erase M) (fun N => (N \ L).card.choose 2) 1 fun N hN => by
            have h2 := two_sdiff g (mem_union_left _ (mem_of_mem_erase (mem_of_mem_erase hN)))
            have := Nat.choose_le_choose 2 h2; simpa using this
          change (((Anc F L).erase T3).erase M).card * 1 ≤ _ at hs
          rw [card_erase_of_mem hM, card_erase_of_mem hT3A, hAnc12] at hs; omega
        rw [← add_sum_erase _ _ hT3A, ← add_sum_erase _ _ hM, hT3_3] at hsum15
        change 3 + ((M \ L).card.choose 2 + _) ≤ 15 at hsum15; omega
      -- De 14 paren van Anc binnen Y.powersetCard 2 laten hoogstens 1 paar over!
      let AncP := (Anc F L).biUnion (fun M => (M \ L).powersetCard 2)
      have hAncP_sub : AncP ⊆ Y.powersetCard 2 := fun e he => by
        obtain ⟨M, hM, heM⟩ := mem_biUnion.1 he; obtain ⟨hs, hc⟩ := mem_powersetCard.1 heM
        exact mem_powersetCard.2 ⟨hs.trans (s6_eq1_anc_sub_Y g h6 hx0S hM), hc⟩
      have hAncP_14 : AncP.card = 14 := by
        have hpd : (Anc F L : Set Line).PairwiseDisjoint (fun M => (M \ L).powersetCard 2) := by
          intro M hM N hN hne; rw [Function.onFun, disjoint_left]; intro e he1 he2
          obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 he1).2
          exact hne (g.eq (mem_filter.1 hM).1 (mem_filter.1 hN).1 huv
            (mem_sdiff.1 ((mem_powersetCard.1 he1).1 (mem_insert_self _ _))).1
            (mem_sdiff.1 ((mem_powersetCard.1 he1).1 (mem_insert_of_mem (mem_singleton_self _)))).1
            (mem_sdiff.1 ((mem_powersetCard.1 he2).1 (mem_insert_self _ _))).1
            (mem_sdiff.1 ((mem_powersetCard.1 he2).1 (mem_insert_of_mem (mem_singleton_self _)))).1)
        rw [card_biUnion hpd, ← add_sum_erase _ _ hT3A, card_powersetCard, hT3_3]
        have hcongr : ∑ M ∈ (Anc F L).erase T3, ((M \ L).powersetCard 2).card = ∑ _M ∈ (Anc F L).erase T3, 1 :=
          sum_congr rfl fun M hM => by rw [card_powersetCard, hother_2 M hM]; rfl
        rw [hcongr, sum_const, card_erase_of_mem hT3A, hAnc12]; rfl
      have hmiss_le1 : (Y.powersetCard 2 \ AncP).card ≤ 1 := by
        rw [card_sdiff_of_subset hAncP_sub, card_powersetCard, hY6, hAncP_14]; decide
      let Z3 := Y \ (T3 \ L)
      have hZ3_3 : Z3.card = 3 := by rw [card_sdiff_of_subset (s6_eq1_anc_sub_Y g h6 hx0S hT3A), hY6, hT3_3]
      have hZ3_pairs3 : (Z3.powersetCard 2).card = 3 := by rw [card_powersetCard, hZ3_3]; decide
      obtain ⟨e1p, he1p⟩ := card_pos.1 (by
        have hle := card_le_card (show Z3.powersetCard 2 \ AncP ⊆ Y.powersetCard 2 \ AncP from
          sdiff_subset_sdiff (powersetCard_mono sdiff_subset) (Subset.refl _))
        have := card_sdiff_add_card_inter (Z3.powersetCard 2) AncP; omega : 0 < (Z3.powersetCard 2 ∩ AncP).card)
      obtain ⟨he1pZ, he1pA⟩ := mem_inter.1 he1p
      obtain ⟨e1, he1A, he1pM⟩ := mem_biUnion.1 he1pA
      have he1_neT3 : e1 ≠ T3 := fun h => by
        obtain ⟨u, hu⟩ := card_pos.1 (by rw [(mem_powersetCard.1 he1pZ).2]; omega : 0 < e1p.card)
        exact (mem_sdiff.1 ((mem_powersetCard.1 he1pZ).1 hu)).2 (h ▸ (mem_powersetCard.1 he1pM).1 hu)
      have he1_c2 : (e1 \ L).card = 2 := hother_2 e1 (mem_erase.2 ⟨he1_neT3, he1A⟩)
      have he1_eq : e1 \ L = e1p := (eq_of_subset_of_card_le (mem_powersetCard.1 he1pM).1 (by rw [(mem_powersetCard.1 he1pZ).2, he1_c2])).symm
      obtain ⟨b1, hb1, he1b1⟩ := hAnc_anc e1 he1A
      have hw1c : (Z3 \ (e1 \ L)).card = 1 := by rw [card_sdiff_of_subset (he1_eq ▸ (mem_powersetCard.1 he1pZ).1), hZ3_3, he1_c2]
      obtain ⟨w, hwEq⟩ := card_eq_one.1 hw1c
      have hwZ3 : w ∈ Z3 := (mem_sdiff.1 (hwEq ▸ mem_singleton_self w)).1
      have hwnot1 : w ∉ e1 \ L := (mem_sdiff.1 (hwEq ▸ mem_singleton_self w)).2
      -- 3 kruisparen {w, t} (t ∈ T3 \ L): max 1 ontbreekt uit AncP, max 1 hoort bij b1 → minstens 1 in Anc met b2 ≠ b1!
      let Cross := (T3 \ L).image (fun t => ({w, t} : Finset P))
      have hCross_sub : Cross ⊆ Y.powersetCard 2 := fun e he => by
        obtain ⟨t, ht, rfl⟩ := mem_image.1 he
        have hwt : w ≠ t := fun h => (mem_sdiff.1 hwZ3).2 (h ▸ ht)
        refine mem_powersetCard.2 ⟨fun z hz => ?_, card_pair hwt⟩
        rcases mem_insert.1 hz with rfl | hz; exact (mem_sdiff.1 hwZ3).1; rw [mem_singleton.1 hz]; exact s6_eq1_anc_sub_Y g h6 hx0S hT3A ht
      have hCross_3 : Cross.card = 3 := by
        rw [card_image_of_injOn, hT3_3]
        intro t1 ht1 t2 ht2 hEq
        dsimp only at hEq
        have h1 : t1 ∈ ({w, t2} : Finset P) := by rw [← hEq]; exact mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.1 h1 with h | h; exact absurd h (fun h' => (mem_sdiff.1 hwZ3).2 (h' ▸ ht1)); exact mem_singleton.1 h
      have hCrossA_ge2 : 2 ≤ (Cross ∩ AncP).card := by
        have hle := card_le_card (show Cross \ AncP ⊆ Y.powersetCard 2 \ AncP from sdiff_subset_sdiff hCross_sub (Subset.refl _))
        have := card_sdiff_add_card_inter Cross AncP; omega
      have hnot_b1 : ∃ ep ∈ Cross ∩ AncP, ∀ M ∈ thru (Anc F L) b1, M \ L ≠ ep := by
        by_contra hall; push Not at hall
        have hle1 : (Cross ∩ AncP).card ≤ ((thru (Anc F L) b1).erase e1).card := by
          refine countVia (Cross ∩ AncP) ((thru (Anc F L) b1).erase e1) (fun ep M => M \ L = ep) ?_ ?_
          · intro ep hep; obtain ⟨M, hMb1, hMeq⟩ := hall ep hep
            have hMne1 : M ≠ e1 := fun h => by
              obtain ⟨t, _, htEq⟩ := mem_image.1 (mem_inter.1 hep).1
              exact hwnot1 (h ▸ hMeq.symm ▸ htEq ▸ mem_insert_self _ _)
            exact ⟨M, mem_erase.2 ⟨hMne1, hMb1⟩, hMeq⟩
          · intro ep1 _ ep2 _ M _ h1 h2; exact h1.symm.trans h2
        rw [card_erase_of_mem he1b1] at hle1; have := (mem_filter.1 hb1).2; unfold r at this; omega
      obtain ⟨e2p, he2p, he2notb1⟩ := hnot_b1
      obtain ⟨t, htT3, he2pEq⟩ := mem_image.1 (mem_inter.1 he2p).1
      obtain ⟨e2, he2A, he2pM⟩ := mem_biUnion.1 (mem_inter.1 he2p).2
      have he2_neT3 : e2 ≠ T3 := fun h => (mem_sdiff.1 hwZ3).2 (h ▸ (mem_powersetCard.1 he2pM).1 (he2pEq ▸ mem_insert_self _ _))
      have he2_c2 : (e2 \ L).card = 2 := hother_2 e2 (mem_erase.2 ⟨he2_neT3, he2A⟩)
      have he2_eq : e2 \ L = {w, t} := (eq_of_subset_of_card_le (he2pEq ▸ (mem_powersetCard.1 he2pM).1)
        (by rw [card_pair (show w ≠ t from fun h => (mem_sdiff.1 hwZ3).2 (h ▸ htT3)), he2_c2])).symm
      obtain ⟨b2, hb2, he2b2⟩ := hAnc_anc e2 he2A
      have hb12 : b1 ≠ b2 := fun h => he2notb1 e2 (h ▸ he2b2) (he2_eq.trans he2pEq)
      refine ⟨b1, hb1, b2, hb2, hb12, e1, he1b1, e2, he2b2, he1_c2, he2_c2, ?_⟩
      rw [disjoint_left]; intro z hz1 hz2
      by_cases hzL : z ∈ L
      · exact hb12 ((hAnc_uniq e1 he1A z b1 hzL (mem_filter.1 hb1).1 hz1 (mem_thru.1 he1b1).2).symm.trans
          (hAnc_uniq e2 he2A z b2 hzL (mem_filter.1 hb2).1 hz2 (mem_thru.1 he2b2).2))
      · have hz2' : z ∈ ({w, t} : Finset P) := he2_eq ▸ mem_sdiff.2 ⟨hz2, hzL⟩
        rcases mem_insert.1 hz2' with rfl | h
        · exact hwnot1 (mem_sdiff.2 ⟨hz1, hzL⟩)
        · exact (mem_sdiff.1 ((mem_powersetCard.1 he1pZ).1 (he1_eq ▸ mem_sdiff.2 ⟨hz1, hzL⟩))).2 ((mem_singleton.1 h) ▸ htT3)
  obtain ⟨b1, hb1, b2, hb2, hb12, e1, he1b1, e2, he2b2, he1c2, he2c2, hdisj12⟩ := hex_pair2
  have hcov4 : (e1 \ L ∪ e2 \ L).card = 4 := by
    rw [card_union_of_disjoint (hdisj12.mono sdiff_subset sdiff_subset), he1c2, he2c2]
  have hsubY : e1 \ L ∪ e2 \ L ⊆ Y := union_subset (s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 he1b1).1) (s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 he2b2).1)
  have hdiff2 : (Y \ (e1 \ L ∪ e2 \ L)).card = 2 := by rw [card_sdiff_of_subset hsubY, hY6, hcov4]
  obtain ⟨c0, hc0m, hc0ne⟩ := exists_mem_ne (s := Y \ (e1 \ L ∪ e2 \ L)) (by omega) y0
  have hc0Y5 : c0 ∈ Y5 := mem_erase.2 ⟨hc0ne, (mem_sdiff.1 hc0m).1⟩
  have hc0not1 : c0 ∉ e1 := fun h => (mem_sdiff.1 hc0m).2 (mem_union_left _ (mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (mem_sdiff.1 hc0m).1)).2⟩))
  have hc0not2 : c0 ∉ e2 := fun h => (mem_sdiff.1 hc0m).2 (mem_union_right _ (mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (mem_sdiff.1 hc0m).1)).2⟩))
  let R2r := (R2.erase b1).erase b2; let C4 := Y5.erase c0
  have hcard4 : R2r.card = C4.card := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hb12.symm, hb2⟩), card_erase_of_mem hb1, hR2_6, card_erase_of_mem hc0Y5, hY5]
  let e : ↥R2r ≃ ↥C4 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard4])
  let fcol (b : P) : P := if h : b ∈ R2r then (e ⟨b, h⟩).val else y0
  have hfmem : ∀ b ∈ R2r, fcol b ∈ C4 := fun b hb => by simp only [fcol, dite_eq_left hb]; exact (e ⟨b, hb⟩).property
  have hfinj : ∀ b1' ∈ R2r, ∀ b2' ∈ R2r, fcol b1' = fcol b2' → b1' = b2' := fun b1' h1 b2' h2 hEq => by
    simp only [fcol, dite_eq_left h1, dite_eq_left h2] at hEq
    exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
  have hexL : ∀ b : P, ∃ M : Line, b ∈ R2r → M ∈ thru (Anc F L) b ∧ fcol b ∉ M := fun b => by
    by_cases hb : b ∈ R2r
    · obtain ⟨M, hMb, hnot⟩ := s6_eq1_r2_pick_avoid_clean g (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb))).1
        (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb))).2
        (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (hfmem b hb))))).2
      exact ⟨M, fun _ => ⟨hMb, hnot⟩⟩
    · exact ⟨∅, fun h => absurd h hb⟩
  let fLine (b : P) : Line := Classical.choose (hexL b)
  have hfLine : ∀ b ∈ R2r, fLine b ∈ thru (Anc F L) b ∧ fcol b ∉ fLine b := fun b hb => Classical.choose_spec (hexL b) hb
  have hfL_inj : ∀ x ∈ R2r, ∀ y ∈ R2r, fLine x = fLine y → x = y := fun x hx y hy hEq =>
    hAnc_uniq _ (mem_thru.1 (hfLine x hx).1).1 x y (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hx))).1
      (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hy))).1 (mem_thru.1 (hfLine x hx).1).2 (hEq ▸ (mem_thru.1 (hfLine y hy).1).2)
  have hfL_ne12 : ∀ b ∈ R2r, fLine b ≠ e1 ∧ fLine b ≠ e2 := fun b hb =>
    ⟨fun h => ne_of_mem_erase (mem_of_mem_erase hb) (hAnc_uniq e1 (mem_thru.1 he1b1).1 b b1
        (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb))).1 (mem_filter.1 hb1).1 (h ▸ (mem_thru.1 (hfLine b hb).1).2) (mem_thru.1 he1b1).2),
     fun h => ne_of_mem_erase hb (hAnc_uniq e2 (mem_thru.1 he2b2).1 b b2
        (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb))).1 (mem_filter.1 hb2).1 (h ▸ (mem_thru.1 (hfLine b hb).1).2) (mem_thru.1 he2b2).2)⟩
  let Ccp := insert e1 (insert e2 (R2r.image fLine))
  let cpCol (M : Line) : P := if M = e1 ∨ M = e2 then c0 else if h : ∃ b ∈ R2r, M = fLine b then fcol (Classical.choose h) else y0
  have hc_e1 : cpCol e1 = c0 := by simp [cpCol]
  have hc_e2 : cpCol e2 = c0 := by simp [cpCol]
  have hc_b : ∀ b ∈ R2r, cpCol (fLine b) = fcol b := fun b hb => by
    have hex : ∃ b' ∈ R2r, fLine b = fLine b' := ⟨b, hb, rfl⟩
    simp only [cpCol, ite_eq_right (show ¬ (fLine b = e1 ∨ fLine b = e2) by rintro (h | h); exact (hfL_ne12 b hb).1 h; exact (hfL_ne12 b hb).2 h),
      dite_eq_left hex]
    rw [hfL_inj _ (Classical.choose_spec hex).1 b hb (Classical.choose_spec hex).2.symm]
  refine ⟨Ccp, cpCol,
    fun M hM => by
      rcases mem_insert.1 hM with rfl | hM; exact (mem_thru.1 he1b1).1
      rcases mem_insert.1 hM with rfl | hM; exact (mem_thru.1 he2b2).1
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; exact (mem_thru.1 (hfLine b hb).1).1,
    fun M hM => by
      rcases mem_insert.1 hM with rfl | hM; · rw [hc_e1]; exact ⟨hc0Y5, hc0not1⟩
      rcases mem_insert.1 hM with rfl | hM; · rw [hc_e2]; exact ⟨hc0Y5, hc0not2⟩
      · obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; rw [hc_b b hb]; exact ⟨mem_of_mem_erase (hfmem b hb), (hfLine b hb).2⟩,
    fun M hM N hN hne hEq => by
      rcases mem_insert.1 hM with hM1 | hM <;> rcases mem_insert.1 hN with hN1 | hN
      · exact absurd (hM1.trans hN1.symm) hne
      · rw [hM1] at hEq ⊢
        rcases mem_insert.1 hN with hN2 | hN
        · rw [hN2]; exact hdisj12
        · obtain ⟨b, hb, rfl⟩ := mem_image.1 hN; rw [hc_e1, hc_b b hb] at hEq; exact absurd hEq.symm (ne_of_mem_erase (hfmem b hb))
      · rw [hN1] at hEq ⊢
        rcases mem_insert.1 hM with hM2 | hM
        · rw [hM2]; exact hdisj12.symm
        · obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; rw [hc_b b hb, hc_e1] at hEq; exact absurd hEq (ne_of_mem_erase (hfmem b hb))
      · rcases mem_insert.1 hM with hM2 | hM <;> rcases mem_insert.1 hN with hN2 | hN
        · exact absurd (hM2.trans hN2.symm) hne
        · rw [hM2] at hEq; obtain ⟨b, hb, rfl⟩ := mem_image.1 hN; rw [hc_e2, hc_b b hb] at hEq; exact absurd hEq.symm (ne_of_mem_erase (hfmem b hb))
        · rw [hN2] at hEq; obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; rw [hc_b b hb, hc_e2] at hEq; exact absurd hEq (ne_of_mem_erase (hfmem b hb))
        · obtain ⟨x, hx, rfl⟩ := mem_image.1 hM; obtain ⟨y, hy, rfl⟩ := mem_image.1 hN
          rw [hc_b x hx, hc_b y hy] at hEq; exact absurd (congrArg fLine (hfinj x hx y hy hEq)) hne,
    fun a ha => absurd (card_pos.2 ⟨a, ha⟩) (by rw [hR3_0]; omega),
    fun b hb => by
      by_cases h1 : b = b1
      · rw [h1]
        have hEq1 : Ccp ∩ thru (Anc F L) b1 = {e1} := by
          ext M; simp only [Ccp, mem_inter, mem_insert, mem_image, mem_singleton]; constructor
          · rintro ⟨hM1 | hM2 | ⟨b', hb', rfl⟩, hMb⟩
            · exact hM1
            · exact absurd (hAnc_uniq e2 (mem_thru.1 he2b2).1 b1 b2 (mem_filter.1 hb1).1 (mem_filter.1 hb2).1 (hM2 ▸ (mem_thru.1 hMb).2) (mem_thru.1 he2b2).2) hb12
            · exact absurd (hAnc_uniq _ (mem_thru.1 hMb).1 b' b1 (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb'))).1 (mem_filter.1 hb1).1
                (mem_thru.1 (hfLine b' hb').1).2 (mem_thru.1 hMb).2) (ne_of_mem_erase (mem_of_mem_erase hb'))
          · rintro rfl; exact ⟨Or.inl rfl, he1b1⟩
        rw [hEq1, card_singleton]
      by_cases h2 : b = b2
      · rw [h2]
        have hEq1 : Ccp ∩ thru (Anc F L) b2 = {e2} := by
          ext M; simp only [Ccp, mem_inter, mem_insert, mem_image, mem_singleton]; constructor
          · rintro ⟨hM1 | hM2 | ⟨b', hb', rfl⟩, hMb⟩
            · exact absurd (hAnc_uniq e1 (mem_thru.1 he1b1).1 b1 b2 (mem_filter.1 hb1).1 (mem_filter.1 hb2).1 (mem_thru.1 he1b1).2 (hM1 ▸ (mem_thru.1 hMb).2)) hb12
            · exact hM2
            · exact absurd (hAnc_uniq _ (mem_thru.1 hMb).1 b' b2 (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb'))).1 (mem_filter.1 hb2).1
                (mem_thru.1 (hfLine b' hb').1).2 (mem_thru.1 hMb).2) (ne_of_mem_erase hb')
          · rintro rfl; exact ⟨Or.inr (Or.inl rfl), he2b2⟩
        rw [hEq1, card_singleton]
      · have hbr : b ∈ R2r := mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hb⟩⟩
        have hEq1 : Ccp ∩ thru (Anc F L) b = {fLine b} := by
          ext M; simp only [Ccp, mem_inter, mem_insert, mem_image, mem_singleton]; constructor
          · rintro ⟨hM1 | hM2 | ⟨b', hb', rfl⟩, hMb⟩
            · exact absurd (hAnc_uniq e1 (mem_thru.1 he1b1).1 b b1 (mem_filter.1 hb).1 (mem_filter.1 hb1).1 (hM1 ▸ (mem_thru.1 hMb).2) (mem_thru.1 he1b1).2) h1
            · exact absurd (hAnc_uniq e2 (mem_thru.1 he2b2).1 b b2 (mem_filter.1 hb).1 (mem_filter.1 hb2).1 (hM2 ▸ (mem_thru.1 hMb).2) (mem_thru.1 he2b2).2) h2
            · rw [hAnc_uniq _ (mem_thru.1 hMb).1 b' b (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb'))).1 (mem_filter.1 hb).1
                (mem_thru.1 (hfLine b' hb').1).2 (mem_thru.1 hMb).2]
          · rintro rfl; exact ⟨Or.inr (Or.inr ⟨b, hbr, rfl⟩), (hfLine b hbr).1⟩
        rw [hEq1, card_singleton]⟩

private theorem s6_eq1_copy_eq6_k1 {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {x0 : P} (hx0S : x0 ∈ S6 F L)
    (y0 : P) (hy0Y : y0 ∈ (univ \ L).erase x0)
    (hR3_1 : (L.filter (fun a => r F L a = 3)).card = 1)
    (hR2_5 : (L.filter (fun a => r F L a = 2)).card = 5) :
    let Y := (univ \ L).erase x0
    let R3 := L.filter (fun a => r F L a = 3)
    let R2 := L.filter (fun a => r F L a = 2)
    ∃ (Ccp : Finset Line) (cpCol : Line → P),
      Ccp ⊆ Anc F L ∧
      (∀ M ∈ Ccp, cpCol M ∈ Y.erase y0 ∧ cpCol M ∉ M) ∧
      (∀ M ∈ Ccp, ∀ N ∈ Ccp, M ≠ N → cpCol M = cpCol N → Disjoint M N) ∧
      (∀ a ∈ R3, (Ccp ∩ thru (Anc F L) a).card = 2) ∧
      (∀ b ∈ R2, (Ccp ∩ thru (Anc F L) b).card = 1) := by
  classical
  let Y := (univ \ L).erase x0
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem ((filter_subset _ _) hx0S), card_outside_seven h6]
  let Y5 := Y.erase y0
  have hY5 : Y5.card = 5 := by rw [card_erase_of_mem hy0Y, hY6]
  let R3 := L.filter (fun a => r F L a = 3)
  let R2 := L.filter (fun a => r F L a = 2)
  change R3.card = 1 at hR3_1
  change R2.card = 5 at hR2_5
  have hR32_disj : Disjoint R3 R2 := disjoint_left.2 fun a h1 h2 => by
    have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2; omega
  have hR32_eqL : R3 ∪ R2 = L := eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    (by rw [card_union_of_disjoint hR32_disj, hR3_1, hR2_5, h6])
  have hAnc_uniq : ∀ M ∈ Anc F L, ∀ a b : P, a ∈ L → b ∈ L → a ∈ M → b ∈ M → a = b := fun M hMA a b haL hbL haM hbM => by
    by_contra hne; exact (mem_filter.1 hMA).2.1 (g.eq (mem_filter.1 hMA).1 hL hne haM hbM haL hbL)
  obtain ⟨a0, ha0Eq⟩ := card_eq_one.1 hR3_1
  have ha0 : a0 ∈ R3 := ha0Eq.symm ▸ mem_singleton_self a0
  obtain ⟨hEqY0, h2_0, hpd0⟩ := s6_eq1_r3_partition g h6 hx0S (mem_filter.1 ha0).1 (mem_filter.1 ha0).2
  obtain ⟨e0, he0a0, hy0e0⟩ := mem_biUnion.1 (hEqY0.symm ▸ hy0Y)
  have he0_2 := h2_0 e0 he0a0
  obtain ⟨w1, hw1ML, hw1y0⟩ := exists_mem_ne (s := e0 \ L) (by omega) y0
  have hw1Y5 : w1 ∈ Y5 := mem_erase.2 ⟨hw1y0, s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 he0a0).1 hw1ML⟩
  have he0Eq : e0 \ L = {y0, w1} := (eq_of_subset_of_card_le (fun z hz => by
    rcases mem_insert.1 hz with rfl | hz; exact hy0e0; rw [mem_singleton.1 hz]; exact hw1ML) (by rw [card_pair hw1y0.symm, he0_2])).symm
  have hrem2 : ((thru (Anc F L) a0).erase e0).card = 2 := by
    rw [card_erase_of_mem he0a0]; have := (mem_filter.1 ha0).2; unfold r at this; omega
  obtain ⟨f1, f2, hf12, hf12Eq⟩ := card_eq_two.1 hrem2
  have hf1a0 := mem_of_mem_erase (hf12Eq ▸ mem_insert_self _ _)
  have hf2a0 := mem_of_mem_erase (hf12Eq ▸ mem_insert_of_mem (mem_singleton_self _))
  have hf1_ne_e0 := ne_of_mem_erase (hf12Eq ▸ mem_insert_self _ _)
  have hf2_ne_e0 := ne_of_mem_erase (hf12Eq ▸ mem_insert_of_mem (mem_singleton_self _))
  let Crem := Y5.erase w1
  have hCrem4 : Crem.card = 4 := by rw [card_erase_of_mem hw1Y5, hY5]
  have hf1_sub : f1 \ L ⊆ Crem := fun z hz => by
    have hd := disjoint_left.1 (show Disjoint (f1 \ L) (e0 \ L) from hpd0 hf1a0 he0a0 hf1_ne_e0) hz
    exact mem_erase.2 ⟨fun h => hd (he0Eq.symm ▸ h ▸ mem_insert_of_mem (mem_singleton_self _)),
      mem_erase.2 ⟨fun h => hd (he0Eq.symm ▸ h ▸ mem_insert_self _ _), s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 hf1a0).1 hz⟩⟩
  have hf2_sub : f2 \ L ⊆ Crem := fun z hz => by
    have hd := disjoint_left.1 (show Disjoint (f2 \ L) (e0 \ L) from hpd0 hf2a0 he0a0 hf2_ne_e0) hz
    exact mem_erase.2 ⟨fun h => hd (he0Eq.symm ▸ h ▸ mem_insert_of_mem (mem_singleton_self _)),
      mem_erase.2 ⟨fun h => hd (he0Eq.symm ▸ h ▸ mem_insert_self _ _), s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 hf2a0).1 hz⟩⟩
  let AncR2 := R2.biUnion (fun b => thru (Anc F L) b)
  have hR2_pd : (R2 : Set P).PairwiseDisjoint (fun b => thru (Anc F L) b) := fun b1 h1 b2 h2 hne => by
    rw [Function.onFun, disjoint_left]; intro M hM1 hM2
    exact hne (hAnc_uniq M (mem_thru.1 hM1).1 b1 b2 (mem_filter.1 h1).1 (mem_filter.1 h2).1 (mem_thru.1 hM1).2 (mem_thru.1 hM2).2)
  have hAncR2_10 : AncR2.card = 10 := by
    rw [card_biUnion hR2_pd]
    have hc : ∑ b ∈ R2, (thru (Anc F L) b).card = ∑ _b ∈ R2, 2 := sum_congr rfl fun b hb => (mem_filter.1 hb).2
    rw [hc, sum_const, hR2_5]; rfl
  have hAnc_13 : (Anc F L).card = 13 := by
    have hsr := s6_eq1_sum_r_eq_anc g hL
    have hsumU : ∑ a ∈ L, r F L a = ∑ a ∈ R3 ∪ R2, r F L a := by rw [hR32_eqL]
    rw [← hsr, hsumU, sum_union hR32_disj, ha0Eq, sum_singleton]
    have hc : ∑ b ∈ R2, r F L b = ∑ _b ∈ R2, 2 := sum_congr rfl fun b hb => (mem_filter.1 hb).2
    rw [hc, sum_const, hR2_5, (mem_filter.1 ha0).2]; rfl
  have hAncR2_sub : AncR2 ⊆ Anc F L := fun M hM => by obtain ⟨_, _, hMb⟩ := mem_biUnion.1 hM; exact (mem_thru.1 hMb).1
  have hAncR2_not_a0 : ∀ M ∈ AncR2, M ∉ thru (Anc F L) a0 := fun M hM hMa => by
    obtain ⟨b, hb, hMb⟩ := mem_biUnion.1 hM
    exact disjoint_left.1 hR32_disj ha0 ((hAnc_uniq M (mem_thru.1 hMa).1 b a0 (mem_filter.1 hb).1 (mem_filter.1 ha0).1 (mem_thru.1 hMb).2 (mem_thru.1 hMa).2) ▸ hb)
  have hsum15 := s6_eq1_anc_card_le15 g h6 hx0S
  -- Hoogstens 1 lijn in Anc heeft |M \ L| ≥ 3, en geen enkele heeft ≥ 4!
  have hle3_all : ∀ M ∈ Anc F L, (M \ L).card ≤ 3 := fun M hM => by
    by_contra hgt
    have h4 : 4 ≤ (M \ L).card := by omega
    have hch6 : 6 ≤ (M \ L).card.choose 2 := by have := Nat.choose_le_choose 2 h4; change 6 ≤ (M \ L).card.choose 2 at this; exact this
    have hrest : 12 ≤ ∑ N ∈ (Anc F L).erase M, (N \ L).card.choose 2 := by
      have hs := card_nsmul_le_sum ((Anc F L).erase M) (fun N => (N \ L).card.choose 2) 1 fun N hN => by
        have h2 := two_sdiff g (mem_union_left _ (mem_of_mem_erase hN)); have := Nat.choose_le_choose 2 h2; simpa using this
      change ((Anc F L).erase M).card * 1 ≤ _ at hs; rw [card_erase_of_mem hM, hAnc_13] at hs; omega
    rw [← add_sum_erase _ _ hM] at hsum15; omega
  have hbig_le1 : ((Anc F L).filter (fun M => 3 ≤ (M \ L).card)).card ≤ 1 := by
    apply card_le_one.2; intro M1 h1 M2 h2; by_contra hne
    have h1A := (mem_filter.1 h1).1; have h2A := (mem_filter.1 h2).1
    have hc1 : 3 ≤ (M1 \ L).card.choose 2 := by have := Nat.choose_le_choose 2 (mem_filter.1 h1).2; simpa using this
    have hc2 : 3 ≤ (M2 \ L).card.choose 2 := by have := Nat.choose_le_choose 2 (mem_filter.1 h2).2; simpa using this
    have hrest : 11 ≤ ∑ N ∈ ((Anc F L).erase M1).erase M2, (N \ L).card.choose 2 := by
      have hs := card_nsmul_le_sum (((Anc F L).erase M1).erase M2) (fun N => (N \ L).card.choose 2) 1 fun N hN => by
        have h2' := two_sdiff g (mem_union_left _ (mem_of_mem_erase (mem_of_mem_erase hN))); have := Nat.choose_le_choose 2 h2'; simpa using this
      change (((Anc F L).erase M1).erase M2).card * 1 ≤ _ at hs
      rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hne, h2A⟩), card_erase_of_mem h1A, hAnc_13] at hs; omega
    rw [← add_sum_erase _ _ h1A, ← add_sum_erase _ _ (mem_erase.2 ⟨Ne.symm hne, h2A⟩)] at hsum15; omega
  -- 1. Minstens 2 lijnen van AncR2 gaan door y0 (want in Y5 zijn hoogstens 10 - 2 = 8 paren buiten f1, f2 beschikbaar)!
  have hR2_thru_y0_ge2 : 2 ≤ (AncR2.filter (fun M => y0 ∈ M)).card := by
    let NoY0 := AncR2.filter (fun M => y0 ∉ M)
    have hle8 : NoY0.card ≤ 8 := by
      have hpd : (NoY0 : Set Line).PairwiseDisjoint (fun M => (M \ L).powersetCard 2) := fun M hM N hN hne => by
        rw [Function.onFun, disjoint_left]; intro e he1 he2
        obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 he1).2
        exact hne (g.eq (mem_filter.1 (hAncR2_sub (mem_filter.1 hM).1)).1 (mem_filter.1 (hAncR2_sub (mem_filter.1 hN).1)).1 huv
          (mem_sdiff.1 ((mem_powersetCard.1 he1).1 (mem_insert_self _ _))).1
          (mem_sdiff.1 ((mem_powersetCard.1 he1).1 (mem_insert_of_mem (mem_singleton_self _)))).1
          (mem_sdiff.1 ((mem_powersetCard.1 he2).1 (mem_insert_self _ _))).1
          (mem_sdiff.1 ((mem_powersetCard.1 he2).1 (mem_insert_of_mem (mem_singleton_self _)))).1)
      have hsub : NoY0.biUnion (fun M => (M \ L).powersetCard 2) ⊆ (Y5.powersetCard 2) \ {f1 \ L, f2 \ L} := by
        intro e he; obtain ⟨M, hM, heM⟩ := mem_biUnion.1 he
        obtain ⟨hs, hc⟩ := mem_powersetCard.1 heM
        refine mem_sdiff.2 ⟨mem_powersetCard.2 ⟨fun z hz => mem_erase.2 ⟨fun h => (mem_filter.1 hM).2 (h ▸ (mem_sdiff.1 (hs hz)).1),
          s6_eq1_anc_sub_Y g h6 hx0S (hAncR2_sub (mem_filter.1 hM).1) (hs hz)⟩, hc⟩, fun hin => ?_⟩
        obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hc
        rcases mem_insert.1 hin with h1 | h2
        · have hEq : M = f1 := g.eq (mem_filter.1 (hAncR2_sub (mem_filter.1 hM).1)).1 (mem_filter.1 (mem_thru.1 hf1a0).1).1 huv
            (mem_sdiff.1 (hs (mem_insert_self _ _))).1 (mem_sdiff.1 (hs (mem_insert_of_mem (mem_singleton_self _)))).1
            (mem_sdiff.1 (h1.symm ▸ mem_insert_self _ _)).1 (mem_sdiff.1 (h1.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
          exact hAncR2_not_a0 M (mem_filter.1 hM).1 (hEq ▸ hf1a0)
        · have h2' := mem_singleton.1 h2
          have hEq : M = f2 := g.eq (mem_filter.1 (hAncR2_sub (mem_filter.1 hM).1)).1 (mem_filter.1 (mem_thru.1 hf2a0).1).1 huv
            (mem_sdiff.1 (hs (mem_insert_self _ _))).1 (mem_sdiff.1 (hs (mem_insert_of_mem (mem_singleton_self _)))).1
            (mem_sdiff.1 (h2'.symm ▸ mem_insert_self _ _)).1 (mem_sdiff.1 (h2'.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
          exact hAncR2_not_a0 M (mem_filter.1 hM).1 (hEq ▸ hf2a0)
      have hlow : NoY0.card ≤ (NoY0.biUnion (fun M => (M \ L).powersetCard 2)).card := by
        rw [card_biUnion hpd]
        have hs := card_nsmul_le_sum NoY0 (fun M => ((M \ L).powersetCard 2).card) 1 fun M hM => by
          rw [card_powersetCard]; have h2 := two_sdiff g (mem_union_left _ (hAncR2_sub (mem_filter.1 hM).1))
          have := Nat.choose_le_choose 2 h2; simpa using this
        change NoY0.card * 1 ≤ _ at hs; omega
      have hsub12 : ({f1 \ L, f2 \ L} : Finset (Finset P)) ⊆ Y5.powersetCard 2 := fun e he => by
        rcases mem_insert.1 he with rfl | he
        · exact mem_powersetCard.2 ⟨hf1_sub.trans (erase_subset _ _), h2_0 f1 hf1a0⟩
        · rw [mem_singleton.1 he]; exact mem_powersetCard.2 ⟨hf2_sub.trans (erase_subset _ _), h2_0 f2 hf2a0⟩
      have hne12 : f1 \ L ≠ f2 \ L := fun h => by
        obtain ⟨z, hz⟩ := card_pos.1 (by rw [h2_0 f1 hf1a0]; omega : 0 < (f1 \ L).card)
        exact disjoint_left.1 (show Disjoint (f1 \ L) (f2 \ L) from hpd0 hf1a0 hf2a0 hf12) hz (h ▸ hz)
      have hup : ((Y5.powersetCard 2) \ {f1 \ L, f2 \ L}).card = 8 := by
        rw [card_sdiff_of_subset hsub12, card_powersetCard, hY5, card_pair hne12]; decide
      exact hlow.trans ((card_le_card hsub).trans_eq hup)
    have hpart : (AncR2.filter (fun M => y0 ∈ M)).card + NoY0.card = AncR2.card := by
      rw [← card_union_of_disjoint (disjoint_left.2 fun M h1 h2 => by
        dsimp only [NoY0] at h2; exact (mem_filter.1 h2).2 (mem_filter.1 h1).2)]
      congr 1; ext M; simp only [NoY0, mem_union, mem_filter]; tauto
    omega
  -- Dus ∃ eY ∈ thru (Anc) bY door y0 met (eY \ L).card = 2!
  have hex_eY : ∃ bY ∈ R2, ∃ eY ∈ thru (Anc F L) bY, y0 ∈ eY ∧ (eY \ L).card = 2 := by
    obtain ⟨eY, heY⟩ := card_pos.1 (by
      have hle := card_le_card (show AncR2.filter (fun M => y0 ∈ M) ∩ (Anc F L).filter (fun M => 3 ≤ (M \ L).card) ⊆
        (Anc F L).filter (fun M => 3 ≤ (M \ L).card) from inter_subset_right)
      have := card_sdiff_add_card_inter (AncR2.filter (fun M => y0 ∈ M)) ((Anc F L).filter (fun M => 3 ≤ (M \ L).card))
      omega : 0 < (AncR2.filter (fun M => y0 ∈ M) \ (Anc F L).filter (fun M => 3 ≤ (M \ L).card)).card)
    obtain ⟨h1, h2⟩ := mem_sdiff.1 heY
    obtain ⟨heYR2, hy0in⟩ := mem_filter.1 h1
    obtain ⟨bY, hbY, heYbY⟩ := mem_biUnion.1 heYR2
    have h2l : (eY \ L).card = 2 := by
      have hge2 := two_sdiff g (mem_union_left _ (mem_thru.1 heYbY).1)
      by_contra hne; exact h2 (mem_filter.2 ⟨(mem_thru.1 heYbY).1, by omega⟩)
    exact ⟨bY, hbY, eY, heYbY, hy0in, h2l⟩
  obtain ⟨bY, hbY, eY, heYbY, hy0eY, heYc2⟩ := hex_eY
  obtain ⟨z0, hz0ML, hz0y0⟩ := exists_mem_ne (s := eY \ L) (by omega) y0
  have hz0w1 : z0 ≠ w1 := fun h => hAncR2_not_a0 eY (mem_biUnion.2 ⟨bY, hbY, heYbY⟩)
    (g.eq (mem_filter.1 (mem_thru.1 heYbY).1).1 (mem_filter.1 (mem_thru.1 he0a0).1).1 hw1y0.symm
      hy0eY (h ▸ (mem_sdiff.1 hz0ML).1) (mem_sdiff.1 hy0e0).1 (mem_sdiff.1 hw1ML).1 ▸ he0a0)
  have hz0C : z0 ∈ Crem := mem_erase.2 ⟨hz0w1, mem_erase.2 ⟨hz0y0, s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 heYbY).1 hz0ML⟩⟩
  have heYEq : eY \ L = {y0, z0} := (eq_of_subset_of_card_le (fun z hz => by
    rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hy0eY, (mem_sdiff.1 (mem_of_mem_erase hy0Y)).2⟩
    rw [mem_singleton.1 hz]; exact hz0ML) (by rw [card_pair hz0y0.symm, heYc2])).symm
  -- 2. Minstens 2 lijnen van AncR2 mijden {y0, w1} (max 4 door y0, max 4 door w1), dus ∃ bA ≠ bY, eA ∈ bA mijdt {y0, w1}!
  have hthru_R2_le4 : ∀ x ∈ ({y0, w1} : Finset P), (AncR2.filter (fun M => x ∈ M)).card ≤ 4 := fun x hx => by
    have hxY : x ∈ Y := by rcases mem_insert.1 hx with rfl | hx; exact hy0Y; rw [mem_singleton.1 hx]; exact mem_of_mem_erase hw1Y5
    have hxe0 : x ∈ e0 := (mem_sdiff.1 (he0Eq.symm ▸ hx)).1
    have hpd : (AncR2.filter (fun M => x ∈ M) : Set Line).PairwiseDisjoint (fun M => (M \ L).erase x) := fun M hM N hN hne => by
      rw [Function.onFun, disjoint_left]; intro z hz1 hz2
      exact hne (g.eq (mem_filter.1 (hAncR2_sub (mem_filter.1 hM).1)).1 (mem_filter.1 (hAncR2_sub (mem_filter.1 hN).1)).1
        (ne_of_mem_erase hz1).symm (mem_filter.1 hM).2 (mem_sdiff.1 (mem_of_mem_erase hz1)).1
        (mem_filter.1 hN).2 (mem_sdiff.1 (mem_of_mem_erase hz2)).1)
    have hsub : (AncR2.filter (fun M => x ∈ M)).biUnion (fun M => (M \ L).erase x) ⊆ Crem := fun z hz => by
      obtain ⟨M, hM, hzM⟩ := mem_biUnion.1 hz
      have hne0 : M ≠ e0 := fun h => hAncR2_not_a0 M (mem_filter.1 hM).1 (h ▸ he0a0)
      have hznot : z ∉ ({y0, w1} : Finset P) := fun h => hne0 (g.eq (mem_filter.1 (hAncR2_sub (mem_filter.1 hM).1)).1
        (mem_filter.1 (mem_thru.1 he0a0).1).1 (ne_of_mem_erase hzM).symm (mem_filter.1 hM).2
        (mem_sdiff.1 (mem_of_mem_erase hzM)).1 hxe0 (mem_sdiff.1 (he0Eq.symm ▸ h)).1)
      exact mem_erase.2 ⟨fun h => hznot (h ▸ mem_insert_of_mem (mem_singleton_self _)),
        mem_erase.2 ⟨fun h => hznot (h ▸ mem_insert_self _ _), s6_eq1_anc_sub_Y g h6 hx0S (hAncR2_sub (mem_filter.1 hM).1) (mem_of_mem_erase hzM)⟩⟩
    have hlow : (AncR2.filter (fun M => x ∈ M)).card ≤ ((AncR2.filter (fun M => x ∈ M)).biUnion (fun M => (M \ L).erase x)).card := by
      rw [card_biUnion hpd]
      have hs := card_nsmul_le_sum (AncR2.filter (fun M => x ∈ M)) (fun M => ((M \ L).erase x).card) 1 fun M hM => by
        have h2 := two_sdiff g (mem_union_left _ (hAncR2_sub (mem_filter.1 hM).1))
        rw [card_erase_of_mem (mem_sdiff.2 ⟨(mem_filter.1 hM).2, (mem_sdiff.1 (mem_of_mem_erase hxY)).2⟩)]; omega
      change _ * 1 ≤ _ at hs; omega
    exact hlow.trans ((card_le_card hsub).trans_eq hCrem4)
  have hbad_le9 : (AncR2.filter (fun M => y0 ∈ M) ∪ AncR2.filter (fun M => w1 ∈ M) ∪ (thru (Anc F L) bY).erase eY).card ≤ 9 := by
    have h1 := hthru_R2_le4 y0 (mem_insert_self _ _)
    have h2 := hthru_R2_le4 w1 (mem_insert_of_mem (mem_singleton_self _))
    have h3 : ((thru (Anc F L) bY).erase eY).card = 1 := by rw [card_erase_of_mem heYbY]; have := (mem_filter.1 hbY).2; unfold r at this; omega
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add h1 h2)) (le_of_eq h3))
  obtain ⟨eA, heAS⟩ := card_pos.1 (by
    have := card_sdiff_add_card_inter AncR2 (AncR2.filter (fun M => y0 ∈ M) ∪ AncR2.filter (fun M => w1 ∈ M) ∪ (thru (Anc F L) bY).erase eY)
    have := card_le_card (inter_subset_right (s₁ := AncR2) (s₂ := AncR2.filter (fun M => y0 ∈ M) ∪ AncR2.filter (fun M => w1 ∈ M) ∪ (thru (Anc F L) bY).erase eY))
    omega : 0 < (AncR2 \ (AncR2.filter (fun M => y0 ∈ M) ∪ AncR2.filter (fun M => w1 ∈ M) ∪ (thru (Anc F L) bY).erase eY)).card)
  obtain ⟨heAR2, heAnot⟩ := mem_sdiff.1 heAS
  obtain ⟨bA, hbA, heAbA⟩ := mem_biUnion.1 heAR2
  have hy0notA : y0 ∉ eA := fun h => heAnot (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨heAR2, h⟩)))
  have hw1notA : w1 ∉ eA := fun h => heAnot (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨heAR2, h⟩)))
  have hbYA : bY ≠ bA := fun h => by
    have heAbY : eA ∈ thru (Anc F L) bY := h ▸ heAbA
    have heAneY : eA ≠ eY := fun h' => hy0notA (h' ▸ hy0eY)
    exact heAnot (mem_union_right _ (mem_erase.2 ⟨heAneY, heAbY⟩))
  have heA_sub : eA \ L ⊆ Crem := fun z hz =>
    mem_erase.2 ⟨fun h => hw1notA (h ▸ (mem_sdiff.1 hz).1),
      mem_erase.2 ⟨fun h => hy0notA (h ▸ (mem_sdiff.1 hz).1), s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 heAbA).1 hz⟩⟩
  have heA_le3 := hle3_all eA (mem_thru.1 heAbA).1
  obtain ⟨c2, hc2diff⟩ := card_pos.1 (by rw [card_sdiff_of_subset heA_sub, hCrem4]; omega : 0 < (Crem \ (eA \ L)).card)
  have hc2C : c2 ∈ Crem := (mem_sdiff.1 hc2diff).1
  have hc2notA : c2 ∉ eA := fun h => (mem_sdiff.1 hc2diff).2 (mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hc2C)))).2⟩)
  -- Kies fStar ∈ {f1, f2} dat z0 mijdt!
  have hex_fStar : ∃ fStar ∈ thru (Anc F L) a0, fStar ≠ e0 ∧ fStar \ L ⊆ Crem ∧ z0 ∉ fStar := by
    by_cases hz0f1 : z0 ∈ f1 \ L
    · exact ⟨f2, hf2a0, hf2_ne_e0, hf2_sub, fun hz2 => disjoint_left.1 (show Disjoint (f1 \ L) (f2 \ L) from hpd0 hf1a0 hf2a0 hf12) hz0f1 (mem_sdiff.2 ⟨hz2, (mem_sdiff.1 hz0f1).2⟩)⟩
    · exact ⟨f1, hf1a0, hf1_ne_e0, hf1_sub, fun hz1 => hz0f1 (mem_sdiff.2 ⟨hz1, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hz0C)))).2⟩)⟩
  obtain ⟨fStar, hfSa0, hfS_ne_e0, hfS_sub, hz0notfS⟩ := hex_fStar
  let R2r := (R2.erase bY).erase bA; let C3 := Crem.erase c2
  have hcard3 : R2r.card = C3.card := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hbYA.symm, hbA⟩), card_erase_of_mem hbY, hR2_5, card_erase_of_mem hc2C, hCrem4]
  let e : ↥R2r ≃ ↥C3 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard3])
  let fcol (b : P) : P := if h : b ∈ R2r then (e ⟨b, h⟩).val else y0
  have hfmem : ∀ b ∈ R2r, fcol b ∈ C3 := fun b hb => by simp only [fcol, dite_eq_left hb]; exact (e ⟨b, hb⟩).property
  have hfinj : ∀ x ∈ R2r, ∀ y ∈ R2r, fcol x = fcol y → x = y := fun x hx y hy hEq => by
    simp only [fcol, dite_eq_left hx, dite_eq_left hy] at hEq
    exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
  have hexL : ∀ b : P, ∃ M : Line, b ∈ R2r → M ∈ thru (Anc F L) b ∧ fcol b ∉ M := fun b => by
    by_cases hb : b ∈ R2r
    · obtain ⟨M, hMb, hnot⟩ := s6_eq1_r2_pick_avoid_clean g (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb))).1
        (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb))).2
        (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (hfmem b hb)))))).2
      exact ⟨M, fun _ => ⟨hMb, hnot⟩⟩
    · exact ⟨∅, fun h => absurd h hb⟩
  let fLine (b : P) : Line := Classical.choose (hexL b)
  have hfLine : ∀ b ∈ R2r, fLine b ∈ thru (Anc F L) b ∧ fcol b ∉ fLine b := fun b hb => Classical.choose_spec (hexL b) hb
  have hdisj_e0_eA : Disjoint e0 eA := by
    rw [disjoint_left]; intro z hz0 hzA
    by_cases hzL : z ∈ L
    · have hza := hAnc_uniq e0 (mem_thru.1 he0a0).1 z a0 hzL (mem_filter.1 ha0).1 hz0 (mem_thru.1 he0a0).2
      have hzb := hAnc_uniq eA (mem_thru.1 heAbA).1 z bA hzL (mem_filter.1 hbA).1 hzA (mem_thru.1 heAbA).2
      exact disjoint_left.1 hR32_disj ha0 ((hza.symm.trans hzb) ▸ hbA)
    · have hz0' : z ∈ ({y0, w1} : Finset P) := he0Eq ▸ mem_sdiff.2 ⟨hz0, hzL⟩
      rcases mem_insert.1 hz0' with rfl | h; exact hy0notA hzA; exact hw1notA ((mem_singleton.1 h) ▸ hzA)
  have hdisj_fS_eY : Disjoint fStar eY := by
    rw [disjoint_left]; intro z hz1 hz2
    by_cases hzL : z ∈ L
    · have hza := hAnc_uniq fStar (mem_thru.1 hfSa0).1 z a0 hzL (mem_filter.1 ha0).1 hz1 (mem_thru.1 hfSa0).2
      have hzb := hAnc_uniq eY (mem_thru.1 heYbY).1 z bY hzL (mem_filter.1 hbY).1 hz2 (mem_thru.1 heYbY).2
      exact disjoint_left.1 hR32_disj ha0 ((hza.symm.trans hzb) ▸ hbY)
    · have hz2' : z ∈ ({y0, z0} : Finset P) := heYEq ▸ mem_sdiff.2 ⟨hz2, hzL⟩
      rcases mem_insert.1 hz2' with rfl | h
      · exact ne_of_mem_erase (mem_of_mem_erase (hfS_sub (mem_sdiff.2 ⟨hz1, hzL⟩))) rfl
      · exact hz0notfS ((mem_singleton.1 h) ▸ hz1)
  have hne_a0_R2 : ∀ M ∈ thru (Anc F L) a0, ∀ N ∈ AncR2, M ≠ N := fun M hMa N hNR2 h => hAncR2_not_a0 N hNR2 (h ▸ hMa)
  have hfL_inj : ∀ x ∈ R2r, ∀ y ∈ R2r, fLine x = fLine y → x = y := fun x hx y hy hEq =>
    hAnc_uniq _ (mem_thru.1 (hfLine x hx).1).1 x y (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hx))).1
      (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hy))).1 (mem_thru.1 (hfLine x hx).1).2 (hEq ▸ (mem_thru.1 (hfLine y hy).1).2)
  have hfL_neYA : ∀ b ∈ R2r, fLine b ≠ eY ∧ fLine b ≠ eA := fun b hb =>
    ⟨fun h => ne_of_mem_erase (mem_of_mem_erase hb) (hAnc_uniq eY (mem_thru.1 heYbY).1 b bY
        (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb))).1 (mem_filter.1 hbY).1 (h ▸ (mem_thru.1 (hfLine b hb).1).2) (mem_thru.1 heYbY).2),
     fun h => ne_of_mem_erase hb (hAnc_uniq eA (mem_thru.1 heAbA).1 b bA
        (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb))).1 (mem_filter.1 hbA).1 (h ▸ (mem_thru.1 (hfLine b hb).1).2) (mem_thru.1 heAbA).2)⟩
  let Ccp := insert e0 (insert fStar (insert eA (insert eY (R2r.image fLine))))
  let cpCol (M : Line) : P :=
    if M = e0 ∨ M = eA then c2 else if M = fStar ∨ M = eY then w1
    else if h : ∃ b ∈ R2r, M = fLine b then fcol (Classical.choose h) else y0
  have hc_e0 : cpCol e0 = c2 := by simp [cpCol]
  have hc_eA : cpCol eA = c2 := by simp [cpCol]
  have hc_fS : cpCol fStar = w1 := by simp [cpCol, hfS_ne_e0, hne_a0_R2 fStar hfSa0 eA heAR2]
  have hc_eY : cpCol eY = w1 := by
    have hYA : eY ≠ eA := fun h => hbYA (hAnc_uniq eY (mem_thru.1 heYbY).1 bY bA (mem_filter.1 hbY).1 (mem_filter.1 hbA).1 (mem_thru.1 heYbY).2 (h ▸ (mem_thru.1 heAbA).2))
    simp [cpCol, (hne_a0_R2 e0 he0a0 eY (mem_biUnion.2 ⟨bY, hbY, heYbY⟩)).symm, hYA]
  have hc_b : ∀ b ∈ R2r, cpCol (fLine b) = fcol b := fun b hb => by
    have hex : ∃ b' ∈ R2r, fLine b = fLine b' := ⟨b, hb, rfl⟩
    have hR2b : fLine b ∈ AncR2 := mem_biUnion.2 ⟨b, mem_of_mem_erase (mem_of_mem_erase hb), (hfLine b hb).1⟩
    simp only [cpCol,
      ite_eq_right (show ¬ (fLine b = e0 ∨ fLine b = eA) by rintro (h | h); exact (hne_a0_R2 e0 he0a0 _ hR2b) h.symm; exact (hfL_neYA b hb).2 h),
      ite_eq_right (show ¬ (fLine b = fStar ∨ fLine b = eY) by rintro (h | h); exact (hne_a0_R2 fStar hfSa0 _ hR2b) h.symm; exact (hfL_neYA b hb).1 h),
      dite_eq_left hex]
    rw [hfL_inj _ (Classical.choose_spec hex).1 b hb (Classical.choose_spec hex).2.symm]
  have hcol_disj : ∀ b ∈ R2r, fcol b ≠ c2 ∧ fcol b ≠ w1 := fun b hb =>
    ⟨ne_of_mem_erase (hfmem b hb), ne_of_mem_erase (mem_of_mem_erase (hfmem b hb))⟩
  have hw1not_eY : w1 ∉ eY := fun h => by
    have : w1 ∈ ({y0, z0} : Finset P) := heYEq ▸ mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase hw1Y5))).2⟩
    rcases mem_insert.1 this with h' | h'; exact hw1y0 h'; exact hz0w1 (mem_singleton.1 h').symm
  have hc2not_e0 : c2 ∉ e0 := fun h => by
    have : c2 ∈ ({y0, w1} : Finset P) := he0Eq ▸ mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hc2C)))).2⟩
    rcases mem_insert.1 this with h' | h'; exact ne_of_mem_erase (mem_of_mem_erase hc2C) h'
    exact ne_of_mem_erase hc2C (mem_singleton.1 h')
  refine ⟨Ccp, cpCol,
    fun M hM => by
      rcases mem_insert.1 hM with rfl | hM; exact (mem_thru.1 he0a0).1
      rcases mem_insert.1 hM with rfl | hM; exact (mem_thru.1 hfSa0).1
      rcases mem_insert.1 hM with rfl | hM; exact (mem_thru.1 heAbA).1
      rcases mem_insert.1 hM with rfl | hM; exact (mem_thru.1 heYbY).1
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; exact (mem_thru.1 (hfLine b hb).1).1,
    fun M hM => by
      rcases mem_insert.1 hM with rfl | hM; · rw [hc_e0]; exact ⟨mem_of_mem_erase hc2C, hc2not_e0⟩
      rcases mem_insert.1 hM with rfl | hM
      · rw [hc_fS]; exact ⟨hw1Y5, fun h => ne_of_mem_erase (hfS_sub (mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase hw1Y5))).2⟩)) rfl⟩
      rcases mem_insert.1 hM with rfl | hM; · rw [hc_eA]; exact ⟨mem_of_mem_erase hc2C, hc2notA⟩
      rcases mem_insert.1 hM with rfl | hM; · rw [hc_eY]; exact ⟨hw1Y5, hw1not_eY⟩
      · obtain ⟨b, hb, rfl⟩ := mem_image.1 hM; rw [hc_b b hb]
        exact ⟨mem_of_mem_erase (mem_of_mem_erase (hfmem b hb)), (hfLine b hb).2⟩,
    fun M hM N hN hne hEq => by
      -- 3 disjuncte kleurklassen: {c2} (e0, eA), {w1} (fStar, eY), C3 (fLine b)!
      have hcl : ∀ X ∈ Ccp, ((X = e0 ∨ X = eA) ∧ cpCol X = c2) ∨ ((X = fStar ∨ X = eY) ∧ cpCol X = w1) ∨
          (∃ b ∈ R2r, X = fLine b ∧ cpCol X = fcol b) := fun X hX => by
        rcases mem_insert.1 hX with rfl | hX; exact Or.inl ⟨Or.inl rfl, hc_e0⟩
        rcases mem_insert.1 hX with rfl | hX; exact Or.inr (Or.inl ⟨Or.inl rfl, hc_fS⟩)
        rcases mem_insert.1 hX with rfl | hX; exact Or.inl ⟨Or.inr rfl, hc_eA⟩
        rcases mem_insert.1 hX with rfl | hX; exact Or.inr (Or.inl ⟨Or.inr rfl, hc_eY⟩)
        obtain ⟨b, hb, rfl⟩ := mem_image.1 hX; exact Or.inr (Or.inr ⟨b, hb, rfl, hc_b b hb⟩)
      rcases hcl M hM with ⟨hM1, hcM⟩ | ⟨hM2, hcM⟩ | ⟨bm, hbm, rfl, hcM⟩ <;>
        rcases hcl N hN with ⟨hN1, hcN⟩ | ⟨hN2, hcN⟩ | ⟨bn, hbn, rfl, hcN⟩
      · rcases hM1 with rfl | rfl <;> rcases hN1 with rfl | rfl
        · exact absurd rfl hne
        · exact hdisj_e0_eA
        · exact hdisj_e0_eA.symm
        · exact absurd rfl hne
      · rw [hcM, hcN] at hEq; exact absurd hEq (ne_of_mem_erase hc2C)
      · rw [hcM, hcN] at hEq; exact absurd hEq.symm (hcol_disj bn hbn).1
      · rw [hcM, hcN] at hEq; exact absurd hEq.symm (ne_of_mem_erase hc2C)
      · rcases hM2 with rfl | rfl <;> rcases hN2 with rfl | rfl
        · exact absurd rfl hne
        · exact hdisj_fS_eY
        · exact hdisj_fS_eY.symm
        · exact absurd rfl hne
      · rw [hcM, hcN] at hEq; exact absurd hEq.symm (hcol_disj bn hbn).2
      · rw [hcM, hcN] at hEq; exact absurd hEq (hcol_disj bm hbm).1
      · rw [hcM, hcN] at hEq; exact absurd hEq (hcol_disj bm hbm).2
      · rw [hcM, hcN] at hEq; exact absurd (congrArg fLine (hfinj bm hbm bn hbn hEq)) hne,
    fun a ha => by
      have hae : a = a0 := mem_singleton.1 (ha0Eq ▸ ha); rw [hae]
      have hEq2 : Ccp ∩ thru (Anc F L) a0 = {e0, fStar} := by
        ext M; simp only [Ccp, mem_inter, mem_insert, mem_image, mem_singleton]; constructor
        · rintro ⟨h1 | h2 | h3 | h4 | ⟨b, hb, rfl⟩, hMa⟩
          · exact Or.inl h1
          · exact Or.inr h2
          · exact absurd (h3 ▸ hMa) (hAncR2_not_a0 eA heAR2)
          · exact absurd (h4 ▸ hMa) (hAncR2_not_a0 eY (mem_biUnion.2 ⟨bY, hbY, heYbY⟩))
          · exact absurd hMa (hAncR2_not_a0 _ (mem_biUnion.2 ⟨b, mem_of_mem_erase (mem_of_mem_erase hb), (hfLine b hb).1⟩))
        · rintro (rfl | rfl); exact ⟨Or.inl rfl, he0a0⟩; exact ⟨Or.inr (Or.inl rfl), hfSa0⟩
      rw [hEq2, card_pair hfS_ne_e0.symm],
    fun b hb => by
      by_cases h1 : b = bY
      · rw [h1]
        have hEq1 : Ccp ∩ thru (Anc F L) bY = {eY} := by
          ext M; simp only [Ccp, mem_inter, mem_insert, mem_image, mem_singleton]; constructor
          · rintro ⟨hM1 | hM2 | hM3 | hM4 | ⟨b', hb', rfl⟩, hMb⟩
            · exact absurd he0a0 (hAncR2_not_a0 e0 (mem_biUnion.2 ⟨bY, hbY, hM1 ▸ hMb⟩))
            · exact absurd hfSa0 (hAncR2_not_a0 fStar (mem_biUnion.2 ⟨bY, hbY, hM2 ▸ hMb⟩))
            · exact absurd (hAnc_uniq eA (mem_thru.1 heAbA).1 bY bA (mem_filter.1 hbY).1 (mem_filter.1 hbA).1 (hM3 ▸ (mem_thru.1 hMb).2) (mem_thru.1 heAbA).2) hbYA
            · exact hM4
            · exact absurd (hAnc_uniq _ (mem_thru.1 hMb).1 b' bY (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb'))).1 (mem_filter.1 hbY).1
                (mem_thru.1 (hfLine b' hb').1).2 (mem_thru.1 hMb).2) (ne_of_mem_erase (mem_of_mem_erase hb'))
          · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), heYbY⟩
        rw [hEq1, card_singleton]
      by_cases h2 : b = bA
      · rw [h2]
        have hEq1 : Ccp ∩ thru (Anc F L) bA = {eA} := by
          ext M; simp only [Ccp, mem_inter, mem_insert, mem_image, mem_singleton]; constructor
          · rintro ⟨hM1 | hM2 | hM3 | hM4 | ⟨b', hb', rfl⟩, hMb⟩
            · exact absurd he0a0 (hAncR2_not_a0 e0 (mem_biUnion.2 ⟨bA, hbA, hM1 ▸ hMb⟩))
            · exact absurd hfSa0 (hAncR2_not_a0 fStar (mem_biUnion.2 ⟨bA, hbA, hM2 ▸ hMb⟩))
            · exact hM3
            · exact absurd (hAnc_uniq eY (mem_thru.1 heYbY).1 bY bA (mem_filter.1 hbY).1 (mem_filter.1 hbA).1 (mem_thru.1 heYbY).2 (hM4 ▸ (mem_thru.1 hMb).2)) hbYA
            · exact absurd (hAnc_uniq _ (mem_thru.1 hMb).1 b' bA (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb'))).1 (mem_filter.1 hbA).1
                (mem_thru.1 (hfLine b' hb').1).2 (mem_thru.1 hMb).2) (ne_of_mem_erase hb')
          · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inl rfl)), heAbA⟩
        rw [hEq1, card_singleton]
      · have hbr : b ∈ R2r := mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hb⟩⟩
        have hEq1 : Ccp ∩ thru (Anc F L) b = {fLine b} := by
          ext M; simp only [Ccp, mem_inter, mem_insert, mem_image, mem_singleton]; constructor
          · rintro ⟨hM1 | hM2 | hM3 | hM4 | ⟨b', hb', rfl⟩, hMb⟩
            · exact absurd he0a0 (hAncR2_not_a0 e0 (mem_biUnion.2 ⟨b, hb, hM1 ▸ hMb⟩))
            · exact absurd hfSa0 (hAncR2_not_a0 fStar (mem_biUnion.2 ⟨b, hb, hM2 ▸ hMb⟩))
            · exact absurd (hAnc_uniq eA (mem_thru.1 heAbA).1 b bA (mem_filter.1 hb).1 (mem_filter.1 hbA).1 (hM3 ▸ (mem_thru.1 hMb).2) (mem_thru.1 heAbA).2) h2
            · exact absurd (hAnc_uniq eY (mem_thru.1 heYbY).1 b bY (mem_filter.1 hb).1 (mem_filter.1 hbY).1 (hM4 ▸ (mem_thru.1 hMb).2) (mem_thru.1 heYbY).2) h1
            · rw [hAnc_uniq _ (mem_thru.1 hMb).1 b' b (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb'))).1 (mem_filter.1 hb).1
                (mem_thru.1 (hfLine b' hb').1).2 (mem_thru.1 hMb).2]
          · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨b, hbr, rfl⟩))), (hfLine b hbr).1⟩
        rw [hEq1, card_singleton]⟩

private theorem s6_eq1_copy_eq6_k23 {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {x0 : P} (hx0S : x0 ∈ S6 F L)
    (y0 : P) (hy0Y : y0 ∈ (univ \ L).erase x0)
    (hk23 : 2 ≤ (L.filter (fun a => r F L a = 3)).card ∧ (L.filter (fun a => r F L a = 3)).card ≤ 3)
    (hsum6 : (L.filter (fun a => r F L a = 3)).card + (L.filter (fun a => r F L a = 2)).card = 6) :
    let Y := (univ \ L).erase x0
    let R3 := L.filter (fun a => r F L a = 3)
    let R2 := L.filter (fun a => r F L a = 2)
    ∃ (Ccp : Finset Line) (cpCol : Line → P),
      Ccp ⊆ Anc F L ∧
      (∀ M ∈ Ccp, cpCol M ∈ Y.erase y0 ∧ cpCol M ∉ M) ∧
      (∀ M ∈ Ccp, ∀ N ∈ Ccp, M ≠ N → cpCol M = cpCol N → Disjoint M N) ∧
      (∀ a ∈ R3, (Ccp ∩ thru (Anc F L) a).card = 2) ∧
      (∀ b ∈ R2, (Ccp ∩ thru (Anc F L) b).card = 1) := by
  classical
  let Y := (univ \ L).erase x0
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem ((filter_subset _ _) hx0S), card_outside_seven h6]
  let Y5 := Y.erase y0
  have hY5 : Y5.card = 5 := by rw [card_erase_of_mem hy0Y, hY6]
  let R3 := L.filter (fun a => r F L a = 3)
  let R2 := L.filter (fun a => r F L a = 2)
  change 2 ≤ R3.card ∧ R3.card ≤ 3 at hk23
  change R3.card + R2.card = 6 at hsum6
  have hR32_disj : Disjoint R3 R2 := disjoint_left.2 fun a h1 h2 => by
    have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2; omega
  have hR32_eqL : R3 ∪ R2 = L := eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    (by rw [card_union_of_disjoint hR32_disj, hsum6, h6])
  have hAnc_uniq : ∀ M ∈ Anc F L, ∀ a b : P, a ∈ L → b ∈ L → a ∈ M → b ∈ M → a = b := fun M hMA a b haL hbL haM hbM => by
    by_contra hne; exact (mem_filter.1 hMA).2.1 (g.eq (mem_filter.1 hMA).1 hL hne haM hbM haL hbL)
  let k := R3.card
  have hk_ge2 : 2 ≤ k := hk23.1
  have hk_le3 : k ≤ 3 := hk23.2
  have hk_sum : k + R2.card = 6 := hsum6
  have hAnc_card : (Anc F L).card = 12 + k := by
    have hsr := s6_eq1_sum_r_eq_anc g hL
    have hsumU : ∑ a ∈ L, r F L a = ∑ a ∈ R3 ∪ R2, r F L a := by rw [hR32_eqL]
    rw [← hsr, hsumU, sum_union hR32_disj]
    have hc3 : ∑ a ∈ R3, r F L a = ∑ _a ∈ R3, 3 := sum_congr rfl fun a ha => (mem_filter.1 ha).2
    have hc2 : ∑ b ∈ R2, r F L b = ∑ _b ∈ R2, 2 := sum_congr rfl fun b hb => (mem_filter.1 hb).2
    rw [hc3, hc2, sum_const, sum_const]; change k * 3 + R2.card * 2 = 12 + k; omega
  have hsum15 := s6_eq1_anc_card_le15 g h6 hx0S
  -- Alle 12 + k ≥ 14 lijnen van Anc zijn 2-lijnen!
  have hAnc_all2 : ∀ M ∈ Anc F L, (M \ L).card = 2 := fun M hM => by
    have hge2 := two_sdiff g (mem_union_left _ hM)
    by_contra hne
    have h3 : 3 ≤ (M \ L).card := by omega
    have hch3 : 3 ≤ (M \ L).card.choose 2 := by have := Nat.choose_le_choose 2 h3; simpa using this
    have hrest : 12 + k - 1 ≤ ∑ N ∈ (Anc F L).erase M, (N \ L).card.choose 2 := by
      have hs := card_nsmul_le_sum ((Anc F L).erase M) (fun N => (N \ L).card.choose 2) 1 fun N hN => by
        have h2 := two_sdiff g (mem_union_left _ (mem_of_mem_erase hN)); have := Nat.choose_le_choose 2 h2; simpa using this
      change ((Anc F L).erase M).card * 1 ≤ _ at hs; rw [card_erase_of_mem hM, hAnc_card] at hs; omega
    rw [← add_sum_erase _ _ hM] at hsum15; omega
  -- Hoogstens 3 - k ≤ 1 paar in Y.powersetCard 2 ontbreekt uit Anc!
  let AncP := (Anc F L).image (fun M => M \ L)
  have hAncP_sub : AncP ⊆ Y.powersetCard 2 := fun e he => by
    obtain ⟨M, hM, rfl⟩ := mem_image.1 he; exact mem_powersetCard.2 ⟨s6_eq1_anc_sub_Y g h6 hx0S hM, hAnc_all2 M hM⟩
  have hAncP_card : AncP.card = 12 + k := by
    rw [card_image_of_injOn, hAnc_card]
    intro M1 h1 M2 h2 hEq
    obtain ⟨u, v, huv, h1e⟩ := card_eq_two.1 (hAnc_all2 M1 h1)
    have h2e : M2 \ L = {u, v} := hEq.symm.trans h1e
    exact g.eq (mem_filter.1 h1).1 (mem_filter.1 h2).1 huv
      (mem_sdiff.1 (h1e.symm ▸ mem_insert_self _ _)).1 (mem_sdiff.1 (h1e.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
      (mem_sdiff.1 (h2e.symm ▸ mem_insert_self _ _)).1 (mem_sdiff.1 (h2e.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
  have hmiss_card : (Y.powersetCard 2 \ AncP).card = 3 - k := by
    rw [card_sdiff_of_subset hAncP_sub, card_powersetCard, hY6, hAncP_card]; change 15 - (12 + k) = 3 - k; omega
  -- Cykel voor R3 (k ∈ {2, 3}):
  let eR3 : Fin k ≃ ↥R3 := (R3.equivFin).symm
  let aOf (i : Fin k) : P := (eR3 i).val
  have haOf : ∀ i : Fin k, aOf i ∈ R3 := fun i => (eR3 i).property
  have haOf_inj : ∀ i j : Fin k, aOf i = aOf j → i = j := fun i j h => eR3.injective (Subtype.ext h)
  have hr3_y0 : ∀ i : Fin k, ∃ M ∈ thru (Anc F L) (aOf i), ∃ w ∈ Y5, M \ L = {y0, w} := fun i => by
    obtain ⟨hEqY, h2, _⟩ := s6_eq1_r3_partition g h6 hx0S (mem_filter.1 (haOf i)).1 (mem_filter.1 (haOf i)).2
    obtain ⟨M, hMa, hyM⟩ := mem_biUnion.1 (hEqY.symm ▸ hy0Y)
    obtain ⟨w, hwML, hwy0⟩ := exists_mem_ne (s := M \ L) (by rw [h2 M hMa]; omega) y0
    exact ⟨M, hMa, w, mem_erase.2 ⟨hwy0, s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 hMa).1 hwML⟩,
      (eq_of_subset_of_card_le (fun z hz => by rcases mem_insert.1 hz with rfl | hz; exact hyM; rw [mem_singleton.1 hz]; exact hwML)
        (by rw [card_pair hwy0.symm, h2 M hMa])).symm⟩
  let eY0 (i : Fin k) : Line := Classical.choose (hr3_y0 i)
  let wOf (i : Fin k) : P := Classical.choose (Classical.choose_spec (hr3_y0 i)).2
  have heY0_spec : ∀ i : Fin k, eY0 i ∈ thru (Anc F L) (aOf i) ∧ wOf i ∈ Y5 ∧ eY0 i \ L = {y0, wOf i} := fun i =>
    ⟨(Classical.choose_spec (hr3_y0 i)).1, (Classical.choose_spec (Classical.choose_spec (hr3_y0 i)).2).1,
     (Classical.choose_spec (Classical.choose_spec (hr3_y0 i)).2).2⟩
  have hwOf_inj : ∀ i j : Fin k, wOf i = wOf j → i = j := fun i j hEq => by
    have h1 := heY0_spec i; have h2 := heY0_spec j
    have hwj : wOf i ∈ eY0 j := by
      have hm := (mem_sdiff.1 (h2.2.2.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
      rw [← hEq] at hm; exact hm
    have hEqM := g.eq (mem_filter.1 (mem_thru.1 h1.1).1).1 (mem_filter.1 (mem_thru.1 h2.1).1).1 (ne_of_mem_erase h1.2.1).symm
      (mem_sdiff.1 (h1.2.2.symm ▸ mem_insert_self _ _)).1 (mem_sdiff.1 (h1.2.2.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
      (mem_sdiff.1 (h2.2.2.symm ▸ mem_insert_self _ _)).1 hwj
    exact haOf_inj i j (hAnc_uniq _ (mem_thru.1 h1.1).1 _ _ (mem_filter.1 (haOf i)).1 (mem_filter.1 (haOf j)).1
      (mem_thru.1 h1.1).2 (hEqM ▸ (mem_thru.1 h2.1).2))
  let nxt (i : Fin k) : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hnxt_ne : ∀ i : Fin k, nxt i ≠ i := fun i h => by
    have hv := congrArg Fin.val h; dsimp [nxt] at hv
    by_cases hi : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hi] at hv; omega
    · have hieq : i.val + 1 = k := by omega
      rw [hieq, Nat.mod_self] at hv; omega
  have hnxt_bij : ∀ j : Fin k, ∃ i : Fin k, nxt i = j := fun j => by
    by_cases hj0 : j.val = 0
    · refine ⟨⟨k - 1, by omega⟩, Fin.ext ?_⟩; dsimp [nxt]; rw [show k - 1 + 1 = k by omega, Nat.mod_self, hj0]
    · refine ⟨⟨j.val - 1, by omega⟩, Fin.ext ?_⟩; dsimp [nxt]; rw [show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
  have hnxt_inj : ∀ i1 i2 : Fin k, nxt i1 = nxt i2 → i1 = i2 := fun i1 i2 h => by
    have hv := congrArg Fin.val h; dsimp [nxt] at hv; apply Fin.ext
    by_cases h1 : i1.val + 1 < k <;> by_cases h2 : i2.val + 1 < k
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · have h2e : i2.val + 1 = k := by omega
      rw [Nat.mod_eq_of_lt h1, h2e, Nat.mod_self] at hv; omega
    · have h1e : i1.val + 1 = k := by omega
      rw [h1e, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
    · omega
  have hfCyc_ex : ∀ i : Fin k, ∃ f ∈ thru (Anc F L) (aOf i), f ≠ eY0 i ∧ wOf i ∉ f ∧ wOf (nxt i) ∉ f := fun i => by
    obtain ⟨_, _, hpd⟩ := s6_eq1_r3_partition g h6 hx0S (mem_filter.1 (haOf i)).1 (mem_filter.1 (haOf i)).2
    have h2rem : ((thru (Anc F L) (aOf i)).erase (eY0 i)).card = 2 := by
      rw [card_erase_of_mem (heY0_spec i).1]; have := (mem_filter.1 (haOf i)).2; unfold r at this; omega
    obtain ⟨g1, g2, hg12, hgEq⟩ := card_eq_two.1 h2rem
    have hg1a := mem_of_mem_erase (hgEq ▸ mem_insert_self _ _)
    have hg2a := mem_of_mem_erase (hgEq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hg1ne := ne_of_mem_erase (hgEq ▸ mem_insert_self _ _)
    have hg2ne := ne_of_mem_erase (hgEq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hw_not : ∀ g' ∈ thru (Anc F L) (aOf i), g' ≠ eY0 i → wOf i ∉ g' := fun g' hg' hne h =>
      disjoint_left.1 (show Disjoint (g' \ L) (eY0 i \ L) from hpd hg' (heY0_spec i).1 hne)
        (mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (heY0_spec i).2.1))).2⟩)
        ((heY0_spec i).2.2.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    by_cases h1 : wOf (nxt i) ∈ g1
    · refine ⟨g2, hg2a, hg2ne, hw_not g2 hg2a hg2ne, fun h2 => disjoint_left.1 (show Disjoint (g1 \ L) (g2 \ L) from hpd hg1a hg2a hg12)
        (mem_sdiff.2 ⟨h1, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (heY0_spec (nxt i)).2.1))).2⟩)
        (mem_sdiff.2 ⟨h2, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (heY0_spec (nxt i)).2.1))).2⟩)⟩
    · exact ⟨g1, hg1a, hg1ne, hw_not g1 hg1a hg1ne, h1⟩
  let fCyc (i : Fin k) : Line := Classical.choose (hfCyc_ex i)
  have hfCyc_spec : ∀ i : Fin k, fCyc i ∈ thru (Anc F L) (aOf i) ∧ fCyc i ≠ eY0 i ∧ wOf i ∉ fCyc i ∧ wOf (nxt i) ∉ fCyc i :=
    fun i => Classical.choose_spec (hfCyc_ex i)
  have hdisj_cyc : ∀ i : Fin k, Disjoint (fCyc i) (eY0 (nxt i)) := fun i => by
    rw [disjoint_left]; intro z hz1 hz2
    by_cases hzL : z ∈ L
    · exact hnxt_ne i (haOf_inj (nxt i) i ((hAnc_uniq (eY0 (nxt i)) (mem_thru.1 (heY0_spec (nxt i)).1).1 z (aOf (nxt i)) hzL
        (mem_filter.1 (haOf (nxt i))).1 hz2 (mem_thru.1 (heY0_spec (nxt i)).1).2).symm.trans
        (hAnc_uniq (fCyc i) (mem_thru.1 (hfCyc_spec i).1).1 z (aOf i) hzL (mem_filter.1 (haOf i)).1 hz1 (mem_thru.1 (hfCyc_spec i).1).2)))
    · have hz2' : z ∈ ({y0, wOf (nxt i)} : Finset P) := (heY0_spec (nxt i)).2.2 ▸ mem_sdiff.2 ⟨hz2, hzL⟩
      rcases mem_insert.1 hz2' with rfl | h
      · obtain ⟨_, _, hpd⟩ := s6_eq1_r3_partition g h6 hx0S (mem_filter.1 (haOf i)).1 (mem_filter.1 (haOf i)).2
        exact disjoint_left.1 (show Disjoint (fCyc i \ L) (eY0 i \ L) from hpd (hfCyc_spec i).1 (heY0_spec i).1 (hfCyc_spec i).2.1)
          (mem_sdiff.2 ⟨hz1, hzL⟩) ((heY0_spec i).2.2.symm ▸ mem_insert_self _ _)
      · exact (hfCyc_spec i).2.2.2 ((mem_singleton.1 h) ▸ hz1)
  let Wset := (univ : Finset (Fin k)).image wOf
  have hWsub : Wset ⊆ Y5 := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.1 hz; exact (heY0_spec i).2.1
  have hWcard : Wset.card = k := by rw [card_image_of_injective _ hwOf_inj, card_univ, Fintype.card_fin]
  let Cfree := Y5 \ Wset
  have hCfree_card : Cfree.card = 5 - k := by rw [card_sdiff_of_subset hWsub, hY5, hWcard]
  -- Kies c0 ∈ Cfree met deg_{Anc}(c0) = 5!
  have hex_c0 : ∃ c0 ∈ Cfree, (thru (Anc F L) c0).card = 5 := by
    have hdeg_of_nomiss : ∀ x ∈ Y, (∀ e ∈ Y.powersetCard 2 \ AncP, x ∉ e) → (thru (Anc F L) x).card = 5 := fun x hx hnm => by
      have hge5 : (Y.erase x).card ≤ (thru (Anc F L) x).card := by
        refine countVia (Y.erase x) (thru (Anc F L) x) (fun z M => M \ L = {x, z}) ?_ ?_
        · intro z hz
          have hpair : ({x, z} : Finset P) ∈ Y.powersetCard 2 := mem_powersetCard.2
            ⟨fun w hw => by rcases mem_insert.1 hw with rfl | hw; exact hx; rw [mem_singleton.1 hw]; exact mem_of_mem_erase hz,
             card_pair (ne_of_mem_erase hz).symm⟩
          have hinA : ({x, z} : Finset P) ∈ AncP := by
            by_contra hnot; exact hnm {x, z} (mem_sdiff.2 ⟨hpair, hnot⟩) (mem_insert_self _ _)
          obtain ⟨M, hMA, hMeq⟩ := mem_image.1 hinA
          exact ⟨M, mem_thru.2 ⟨hMA, (mem_sdiff.1 (hMeq.symm ▸ mem_insert_self _ _)).1⟩, hMeq⟩
        · intro z1 hz1 z2 hz2 M _ h1 h2
          have h12 : z1 ∈ ({x, z2} : Finset P) := h2 ▸ h1.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.1 h12 with h | h; exact absurd h (ne_of_mem_erase hz1); exact mem_singleton.1 h
      have hle5 : (thru (Anc F L) x).card ≤ (Y.erase x).card := by
        refine countVia (thru (Anc F L) x) (Y.erase x) (fun M z => z ∈ (M \ L).erase x) ?_ ?_
        · intro M hM; have h2 := hAnc_all2 M (mem_thru.1 hM).1
          obtain ⟨z, hzML, hzx⟩ := exists_mem_ne (s := M \ L) (by omega) x
          exact ⟨z, mem_erase.2 ⟨hzx, s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 hM).1 hzML⟩, mem_erase.2 ⟨hzx, hzML⟩⟩
        · intro M1 h1 M2 h2 z hz hz1 hz2
          exact g.eq (mem_filter.1 (mem_thru.1 h1).1).1 (mem_filter.1 (mem_thru.1 h2).1).1 (ne_of_mem_erase hz).symm
            (mem_thru.1 h1).2 (mem_sdiff.1 (mem_of_mem_erase hz1)).1 (mem_thru.1 h2).2 (mem_sdiff.1 (mem_of_mem_erase hz2)).1
      rw [card_erase_of_mem hx, hY6] at hge5 hle5; omega
    by_cases hk3 : k = 3
    · have hE : Y.powersetCard 2 \ AncP = ∅ := card_eq_zero.1 (by omega)
      obtain ⟨c0, hc0⟩ := card_pos.1 (by omega : 0 < Cfree.card)
      exact ⟨c0, hc0, hdeg_of_nomiss c0 (mem_of_mem_erase (mem_sdiff.1 hc0).1) (fun e he => absurd (hE ▸ he) (notMem_empty _))⟩
    · have hk2 : k = 2 := by omega
      have h1m : (Y.powersetCard 2 \ AncP).card = 1 := by omega
      obtain ⟨eO, heOEq⟩ := card_eq_one.1 h1m
      have heO2 : eO.card = 2 := (mem_powersetCard.1 (mem_sdiff.1 (heOEq ▸ mem_singleton_self eO)).1).2
      have hpos : 0 < (Cfree \ eO).card := by
        have := card_sdiff_add_card_inter Cfree eO
        have := card_le_card (inter_subset_right (s₁ := Cfree) (s₂ := eO)); omega
      obtain ⟨c0, hc0d⟩ := card_pos.1 hpos
      refine ⟨c0, (mem_sdiff.1 hc0d).1, hdeg_of_nomiss c0 (mem_of_mem_erase (mem_sdiff.1 (mem_sdiff.1 hc0d).1).1) ?_⟩
      intro e he; have he_eq : e = eO := mem_singleton.1 (heOEq ▸ he); rw [he_eq]; exact (mem_sdiff.1 hc0d).2
  obtain ⟨c0, hc0Cf, hc0deg5⟩ := hex_c0
  have hc0Y : c0 ∈ Y := mem_of_mem_erase (mem_sdiff.1 hc0Cf).1
  -- Exact R2.card - 1 ankers in R2 dekken c0 ⇒ uniek bStar ∈ R2 mist c0!
  have hcov_card : ∀ x ∈ Y, (L.filter (fun a => ∃ M ∈ thru (Anc F L) a, x ∈ M)).card = (thru (Anc F L) x).card := fun x hx => by
    symm; refine card_bij (fun M hM => Classical.choose (not_disjoint_iff.1 (mem_filter.1 (mem_thru.1 hM).1).2.2.1)) ?_ ?_ ?_
    · intro M hM; have hs := Classical.choose_spec (not_disjoint_iff.1 (mem_filter.1 (mem_thru.1 hM).1).2.2.1)
      exact mem_filter.2 ⟨hs.2, M, mem_thru.2 ⟨(mem_thru.1 hM).1, hs.1⟩, (mem_thru.1 hM).2⟩
    · intro M1 h1 M2 h2 hEq
      have hs1 := Classical.choose_spec (not_disjoint_iff.1 (mem_filter.1 (mem_thru.1 h1).1).2.2.1)
      have hs2 := Classical.choose_spec (not_disjoint_iff.1 (mem_filter.1 (mem_thru.1 h2).1).2.2.1)
      exact g.eq (mem_filter.1 (mem_thru.1 h1).1).1 (mem_filter.1 (mem_thru.1 h2).1).1
        (fun (h : x = _) => (mem_sdiff.1 (mem_of_mem_erase hx)).2 (by rw [h]; exact hs1.2))
        (mem_thru.1 h1).2 hs1.1 (mem_thru.1 h2).2 (hEq ▸ hs2.1)
    · intro a ha; obtain ⟨haL, M, hMa, hxM⟩ := mem_filter.1 ha
      refine ⟨M, mem_thru.2 ⟨(mem_thru.1 hMa).1, hxM⟩, ?_⟩
      have hs := Classical.choose_spec (not_disjoint_iff.1 (mem_filter.1 (mem_thru.1 hMa).1).2.2.1)
      exact hAnc_uniq M (mem_thru.1 hMa).1 _ a hs.2 haL hs.1 (mem_thru.1 hMa).2
  have hR3_cov : ∀ a ∈ R3, ∀ x ∈ Y, ∃ M ∈ thru (Anc F L) a, x ∈ M := fun a ha x hx => by
    obtain ⟨hEqY, _, _⟩ := s6_eq1_r3_partition g h6 hx0S (mem_filter.1 ha).1 (mem_filter.1 ha).2
    have hx' : x ∈ (univ \ L).erase x0 := hx
    obtain ⟨M, hMa, hxM⟩ := mem_biUnion.1 (hEqY.symm ▸ hx'); exact ⟨M, hMa, (mem_sdiff.1 hxM).1⟩
  have hmiss_c0 : (R2.filter (fun b => ∀ M ∈ thru (Anc F L) b, c0 ∉ M)).card = 1 := by
    have hsplit : L.filter (fun a => ∃ M ∈ thru (Anc F L) a, c0 ∈ M) = R3 ∪ R2.filter (fun b => ∃ M ∈ thru (Anc F L) b, c0 ∈ M) := by
      ext a; simp only [mem_union, mem_filter]; constructor
      · rintro ⟨haL, hc⟩; rcases mem_union.1 (hR32_eqL.symm ▸ haL) with h3 | h2; exact Or.inl h3; exact Or.inr ⟨h2, hc⟩
      · rintro (h3 | ⟨h2, hc⟩); exact ⟨(mem_filter.1 h3).1, hR3_cov a h3 c0 hc0Y⟩; exact ⟨(mem_filter.1 h2).1, hc⟩
    have hcc := congrArg Finset.card hsplit
    rw [hcov_card c0 hc0Y, hc0deg5, card_union_of_disjoint (hR32_disj.mono_right (filter_subset _ _))] at hcc
    have hpart : (R2.filter (fun b => ∃ M ∈ thru (Anc F L) b, c0 ∈ M)).card + (R2.filter (fun b => ∀ M ∈ thru (Anc F L) b, c0 ∉ M)).card = R2.card := by
      rw [← card_union_of_disjoint (disjoint_left.2 fun b h1 h2 => by
        obtain ⟨M, hMb, hc0M⟩ := (mem_filter.1 h1).2; exact (mem_filter.1 h2).2 M hMb hc0M)]
      congr 1; ext b; simp only [mem_union, mem_filter]; constructor
      · rintro (⟨hb, _⟩ | ⟨hb, _⟩); exact hb; exact hb
      · intro hb; by_cases h : ∃ M ∈ thru (Anc F L) b, c0 ∈ M
        · exact Or.inl ⟨hb, h⟩
        · push Not at h; exact Or.inr ⟨hb, h⟩
    omega
  obtain ⟨bStar, hbSEq⟩ := card_eq_one.1 hmiss_c0
  have hbS : bStar ∈ R2 := (mem_filter.1 (hbSEq ▸ mem_singleton_self bStar)).1
  have hbS_notc0 : ∀ M ∈ thru (Anc F L) bStar, c0 ∉ M := (mem_filter.1 (hbSEq ▸ mem_singleton_self bStar)).2
  obtain ⟨g1, g2, hg12, hgEq⟩ := card_eq_two.1 (mem_filter.1 hbS).2
  have hg1b : g1 ∈ thru (Anc F L) bStar := hgEq ▸ mem_insert_self _ _
  have hg2b : g2 ∈ thru (Anc F L) bStar := hgEq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hg12_disj : Disjoint (g1 \ L) (g2 \ L) := by
    rw [disjoint_left]; intro z hz1 hz2
    exact hg12 (g.eq (mem_filter.1 (mem_thru.1 hg1b).1).1 (mem_filter.1 (mem_thru.1 hg2b).1).1
      (fun (h : z = bStar) => (mem_sdiff.1 hz1).2 (by rw [h]; exact (mem_filter.1 hbS).1))
      (mem_sdiff.1 hz1).1 (mem_thru.1 hg1b).2 (mem_sdiff.1 hz2).1 (mem_thru.1 hg2b).2)
  have hg_sub : g1 \ L ∪ g2 \ L ⊆ Y.erase c0 := union_subset
    (fun z hz => mem_erase.2 ⟨fun h => hbS_notc0 g1 hg1b (h ▸ (mem_sdiff.1 hz).1), s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 hg1b).1 hz⟩)
    (fun z hz => mem_erase.2 ⟨fun h => hbS_notc0 g2 hg2b (h ▸ (mem_sdiff.1 hz).1), s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 hg2b).1 hz⟩)
  have ht1c : ((Y.erase c0) \ (g1 \ L ∪ g2 \ L)).card = 1 := by
    rw [card_sdiff_of_subset hg_sub, card_erase_of_mem hc0Y, hY6, card_union_of_disjoint hg12_disj,
        hAnc_all2 g1 (mem_thru.1 hg1b).1, hAnc_all2 g2 (mem_thru.1 hg2b).1]
  obtain ⟨t, htEq⟩ := card_eq_one.1 ht1c
  have htY : t ∈ Y := mem_of_mem_erase (mem_sdiff.1 (htEq ▸ mem_singleton_self t)).1
  have htc0 : t ≠ c0 := ne_of_mem_erase (mem_sdiff.1 (htEq ▸ mem_singleton_self t)).1
  have htnot1 : t ∉ g1 \ L := fun h => (mem_sdiff.1 (htEq ▸ mem_singleton_self t)).2 (mem_union_left _ h)
  have htnot2 : t ∉ g2 \ L := fun h => (mem_sdiff.1 (htEq ▸ mem_singleton_self t)).2 (mem_union_right _ h)
  -- (k + 1) + (3 - k) = 4 < 5 ⇒ ∃ b1 ∈ R2.erase bStar, ∃ hB ∈ thru (Anc) b1 met t ∈ hB en c0 ∉ hB!
  have hdeg_t_ge : k + 2 ≤ (thru (Anc F L) t).card := by
    have hge : (Y.erase t).card - (Y.powersetCard 2 \ AncP).card ≤ (thru (Anc F L) t).card := by
      have hsub : (Y.erase t).image (fun z => ({t, z} : Finset P)) ∩ AncP ⊆ (thru (Anc F L) t).image (fun M => M \ L) := fun e he => by
        obtain ⟨heImg, heA⟩ := mem_inter.1 he
        obtain ⟨z, _, rfl⟩ := mem_image.1 heImg
        obtain ⟨M, hMA, hMeq⟩ := mem_image.1 heA
        exact mem_image.2 ⟨M, mem_thru.2 ⟨hMA, (mem_sdiff.1 (hMeq.symm ▸ mem_insert_self _ _)).1⟩, hMeq⟩
      have hcardImg : ((Y.erase t).image (fun z => ({t, z} : Finset P))).card = 5 := by
        rw [card_image_of_injOn, card_erase_of_mem htY, hY6]
        intro z1 hz1 z2 hz2 hEq
        dsimp only at hEq
        have : z1 ∈ ({t, z2} : Finset P) := by rw [← hEq]; exact mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.1 this with h | h; exact absurd h (ne_of_mem_erase hz1); exact mem_singleton.1 h
      have hsubP : (Y.erase t).image (fun z => ({t, z} : Finset P)) ⊆ Y.powersetCard 2 := fun e he => by
        obtain ⟨z, hz, rfl⟩ := mem_image.1 he
        exact mem_powersetCard.2 ⟨fun w hw => by rcases mem_insert.1 hw with rfl | hw; exact htY; rw [mem_singleton.1 hw]; exact mem_of_mem_erase hz,
          card_pair (ne_of_mem_erase hz).symm⟩
      have hdiff_le := card_le_card (show (Y.erase t).image (fun z => ({t, z} : Finset P)) \ AncP ⊆ Y.powersetCard 2 \ AncP from
        sdiff_subset_sdiff hsubP (Subset.refl _))
      have hsp := card_sdiff_add_card_inter ((Y.erase t).image (fun z => ({t, z} : Finset P))) AncP
      have := (card_le_card hsub).trans card_image_le; rw [card_erase_of_mem htY, hY6]; omega
    rw [card_erase_of_mem htY, hY6, hmiss_card] at hge; omega
  have hex_hB : ∃ b1 ∈ R2.erase bStar, ∃ hB ∈ thru (Anc F L) b1, t ∈ hB ∧ c0 ∉ hB := by
    have hcov_t : (L.filter (fun a => ∃ M ∈ thru (Anc F L) a, t ∈ M)).card ≥ k + 2 := by rw [hcov_card t htY]; exact hdeg_t_ge
    have hR2t : 2 ≤ ((R2.erase bStar).filter (fun b => ∃ M ∈ thru (Anc F L) b, t ∈ M)).card := by
      have hsub : L.filter (fun a => ∃ M ∈ thru (Anc F L) a, t ∈ M) ⊆ R3 ∪ (R2.erase bStar).filter (fun b => ∃ M ∈ thru (Anc F L) b, t ∈ M) := by
        intro a ha; obtain ⟨haL, M, hMa, htM⟩ := mem_filter.1 ha
        rcases mem_union.1 (hR32_eqL.symm ▸ haL) with h3 | h2
        · exact mem_union_left _ h3
        · have hne : a ≠ bStar := fun h => by
            rcases mem_insert.1 (hgEq ▸ (h ▸ hMa)) with h1 | h1
            · exact htnot1 (mem_sdiff.2 ⟨h1 ▸ htM, (mem_sdiff.1 (mem_of_mem_erase htY)).2⟩)
            · exact htnot2 (mem_sdiff.2 ⟨(mem_singleton.1 h1) ▸ htM, (mem_sdiff.1 (mem_of_mem_erase htY)).2⟩)
          exact mem_union_right _ (mem_filter.2 ⟨mem_erase.2 ⟨hne, h2⟩, M, hMa, htM⟩)
      have := (card_le_card hsub).trans (card_union_le _ _); omega
    obtain ⟨b1, hb1, b2, hb2, hb12⟩ := one_lt_card.1 (by omega : 1 < ((R2.erase bStar).filter (fun b => ∃ M ∈ thru (Anc F L) b, t ∈ M)).card)
    obtain ⟨hb1R, M1, hM1, ht1⟩ := mem_filter.1 hb1
    obtain ⟨hb2R, M2, hM2, ht2⟩ := mem_filter.1 hb2
    by_cases hc1 : c0 ∈ M1
    · refine ⟨b2, hb2R, M2, hM2, ht2, fun hc2 => hb12 ?_⟩
      have hEqM := g.eq (mem_filter.1 (mem_thru.1 hM1).1).1 (mem_filter.1 (mem_thru.1 hM2).1).1 htc0 ht1 hc1 ht2 hc2
      exact hAnc_uniq M1 (mem_thru.1 hM1).1 b1 b2 (mem_filter.1 (mem_of_mem_erase hb1R)).1 (mem_filter.1 (mem_of_mem_erase hb2R)).1
        (mem_thru.1 hM1).2 (hEqM ▸ (mem_thru.1 hM2).2)
    · exact ⟨b1, hb1R, M1, hM1, ht1, hc1⟩
  obtain ⟨b1, hb1R, hB, hBb1, hthB, hc0nothB⟩ := hex_hB
  have hb1 : b1 ∈ R2 := mem_of_mem_erase hb1R
  have hbS1 : bStar ≠ b1 := (ne_of_mem_erase hb1R).symm
  obtain ⟨u, huML, hut⟩ := exists_mem_ne (s := hB \ L) (by rw [hAnc_all2 hB (mem_thru.1 hBb1).1]; omega) t
  have hhB_eq : hB \ L = {t, u} := (eq_of_subset_of_card_le (fun z hz => by
    rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hthB, (mem_sdiff.1 (mem_of_mem_erase htY)).2⟩
    rw [mem_singleton.1 hz]; exact huML) (by rw [card_pair hut.symm, hAnc_all2 hB (mem_thru.1 hBb1).1])).symm
  have hex_gStar : ∃ gStar ∈ thru (Anc F L) bStar, Disjoint gStar hB := by
    by_cases hug1 : u ∈ g1 \ L
    · refine ⟨g2, hg2b, ?_⟩
      rw [disjoint_left]; intro z hz2 hzhB
      by_cases hzL : z ∈ L
      · exact hbS1 ((hAnc_uniq g2 (mem_thru.1 hg2b).1 z bStar hzL (mem_filter.1 hbS).1 hz2 (mem_thru.1 hg2b).2).symm.trans
          (hAnc_uniq hB (mem_thru.1 hBb1).1 z b1 hzL (mem_filter.1 hb1).1 hzhB (mem_thru.1 hBb1).2))
      · have hzB' : z ∈ ({t, u} : Finset P) := hhB_eq ▸ mem_sdiff.2 ⟨hzhB, hzL⟩
        rcases mem_insert.1 hzB' with rfl | h
        · exact htnot2 (mem_sdiff.2 ⟨hz2, hzL⟩)
        · exact disjoint_left.1 hg12_disj hug1 ((mem_singleton.1 h) ▸ mem_sdiff.2 ⟨hz2, hzL⟩)
    · refine ⟨g1, hg1b, ?_⟩
      rw [disjoint_left]; intro z hz1 hzhB
      by_cases hzL : z ∈ L
      · exact hbS1 ((hAnc_uniq g1 (mem_thru.1 hg1b).1 z bStar hzL (mem_filter.1 hbS).1 hz1 (mem_thru.1 hg1b).2).symm.trans
          (hAnc_uniq hB (mem_thru.1 hBb1).1 z b1 hzL (mem_filter.1 hb1).1 hzhB (mem_thru.1 hBb1).2))
      · have hzB' : z ∈ ({t, u} : Finset P) := hhB_eq ▸ mem_sdiff.2 ⟨hzhB, hzL⟩
        rcases mem_insert.1 hzB' with rfl | h
        · exact htnot1 (mem_sdiff.2 ⟨hz1, hzL⟩)
        · exact hug1 ((mem_singleton.1 h) ▸ mem_sdiff.2 ⟨hz1, hzL⟩)
  obtain ⟨gStar, hgSb, hdisj_gh⟩ := hex_gStar
  -- Nu R2r = (R2.erase bStar).erase b1 op Cfree.erase c0!
  let R2r := (R2.erase bStar).erase b1; let Cr := Cfree.erase c0
  have hcardR : R2r.card = Cr.card := by
    rw [card_erase_of_mem hb1R, card_erase_of_mem hbS, card_erase_of_mem hc0Cf, hCfree_card]; omega
  let e : ↥R2r ≃ ↥Cr := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcardR])
  let fcol (b : P) : P := if h : b ∈ R2r then (e ⟨b, h⟩).val else y0
  have hfmem : ∀ b ∈ R2r, fcol b ∈ Cr := fun b hb => by simp only [fcol, dite_eq_left hb]; exact (e ⟨b, hb⟩).property
  have hfinj : ∀ x ∈ R2r, ∀ y ∈ R2r, fcol x = fcol y → x = y := fun x hx y hy hEq => by
    simp only [fcol, dite_eq_left hx, dite_eq_left hy] at hEq
    exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
  have hexL : ∀ b : P, ∃ M : Line, b ∈ R2r → M ∈ thru (Anc F L) b ∧ fcol b ∉ M := fun b => by
    by_cases hb : b ∈ R2r
    · obtain ⟨M, hMb, hnot⟩ := s6_eq1_r2_pick_avoid_clean g (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb))).1
        (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb))).2
        (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (mem_sdiff.1 (mem_of_mem_erase (hfmem b hb))).1))).2
      exact ⟨M, fun _ => ⟨hMb, hnot⟩⟩
    · exact ⟨∅, fun h => absurd h hb⟩
  let fLine (b : P) : Line := Classical.choose (hexL b)
  have hfLine : ∀ b ∈ R2r, fLine b ∈ thru (Anc F L) b ∧ fcol b ∉ fLine b := fun b hb => Classical.choose_spec (hexL b) hb
  have heY0_inj : ∀ i j : Fin k, eY0 i = eY0 j → i = j := fun i j hEq =>
    haOf_inj i j (hAnc_uniq _ (mem_thru.1 (heY0_spec i).1).1 _ _ (mem_filter.1 (haOf i)).1 (mem_filter.1 (haOf j)).1
      (mem_thru.1 (heY0_spec i).1).2 (hEq ▸ (mem_thru.1 (heY0_spec j).1).2))
  have hfCyc_inj : ∀ i j : Fin k, fCyc i = fCyc j → i = j := fun i j hEq =>
    haOf_inj i j (hAnc_uniq _ (mem_thru.1 (hfCyc_spec i).1).1 _ _ (mem_filter.1 (haOf i)).1 (mem_filter.1 (haOf j)).1
      (mem_thru.1 (hfCyc_spec i).1).2 (hEq ▸ (mem_thru.1 (hfCyc_spec j).1).2))
  have heY0_ne_fCyc : ∀ i j : Fin k, eY0 i ≠ fCyc j := fun i j hEq => by
    have hij := haOf_inj i j (hAnc_uniq _ (mem_thru.1 (heY0_spec i).1).1 _ _ (mem_filter.1 (haOf i)).1 (mem_filter.1 (haOf j)).1
      (mem_thru.1 (heY0_spec i).1).2 (hEq ▸ (mem_thru.1 (hfCyc_spec j).1).2))
    exact (hfCyc_spec j).2.1 (hij ▸ hEq.symm)
  have hR3_ne_R2 : ∀ (i : Fin k) (M : Line), M ∈ thru (Anc F L) (aOf i) → ∀ b ∈ R2, ∀ N ∈ thru (Anc F L) b, M ≠ N :=
    fun i M hMi b hb N hNb hEq => disjoint_left.1 hR32_disj (haOf i)
      ((hAnc_uniq M (mem_thru.1 hMi).1 (aOf i) b (mem_filter.1 (haOf i)).1 (mem_filter.1 hb).1 (mem_thru.1 hMi).2 (hEq ▸ (mem_thru.1 hNb).2)) ▸ hb)
  have hfL_inj : ∀ x ∈ R2r, ∀ y ∈ R2r, fLine x = fLine y → x = y := fun x hx y hy hEq =>
    hAnc_uniq _ (mem_thru.1 (hfLine x hx).1).1 x y (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hx))).1
      (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hy))).1 (mem_thru.1 (hfLine x hx).1).2 (hEq ▸ (mem_thru.1 (hfLine y hy).1).2)
  have hfL_negh : ∀ b ∈ R2r, fLine b ≠ gStar ∧ fLine b ≠ hB := fun b hb =>
    ⟨fun h => ne_of_mem_erase (mem_of_mem_erase hb) (hAnc_uniq gStar (mem_thru.1 hgSb).1 b bStar
        (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb))).1 (mem_filter.1 hbS).1 (h ▸ (mem_thru.1 (hfLine b hb).1).2) (mem_thru.1 hgSb).2),
     fun h => ne_of_mem_erase hb (hAnc_uniq hB (mem_thru.1 hBb1).1 b b1
        (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb))).1 (mem_filter.1 hb1).1 (h ▸ (mem_thru.1 (hfLine b hb).1).2) (mem_thru.1 hBb1).2)⟩
  let Ccp := ((univ : Finset (Fin k)).image eY0) ∪ ((univ : Finset (Fin k)).image fCyc) ∪ insert gStar (insert hB (R2r.image fLine))
  let cpCol (M : Line) : P :=
    if h1 : ∃ i : Fin k, M = eY0 (nxt i) then wOf (Classical.choose h1)
    else if h2 : ∃ i : Fin k, M = fCyc i then wOf (Classical.choose h2)
    else if M = gStar ∨ M = hB then c0
    else if h3 : ∃ b ∈ R2r, M = fLine b then fcol (Classical.choose h3)
    else y0
  have hc_eY0 : ∀ i : Fin k, cpCol (eY0 (nxt i)) = wOf i := fun i => by
    have hex : ∃ j : Fin k, eY0 (nxt i) = eY0 (nxt j) := ⟨i, rfl⟩
    simp only [cpCol, dite_eq_left hex]; rw [hnxt_inj _ i (heY0_inj _ _ (Classical.choose_spec hex).symm)]
  have hc_fCyc : ∀ i : Fin k, cpCol (fCyc i) = wOf i := fun i => by
    have hnot1 : ¬ (∃ j : Fin k, fCyc i = eY0 (nxt j)) := fun ⟨j, h⟩ => heY0_ne_fCyc (nxt j) i h.symm
    have hex : ∃ j : Fin k, fCyc i = fCyc j := ⟨i, rfl⟩
    simp only [cpCol, dite_eq_right hnot1, dite_eq_left hex]; rw [hfCyc_inj _ i (Classical.choose_spec hex).symm]
  have hc_gS : cpCol gStar = c0 := by
    have h1 : ¬ (∃ j : Fin k, gStar = eY0 (nxt j)) := fun ⟨j, h⟩ => hR3_ne_R2 (nxt j) _ (heY0_spec (nxt j)).1 bStar hbS gStar hgSb h.symm
    have h2 : ¬ (∃ j : Fin k, gStar = fCyc j) := fun ⟨j, h⟩ => hR3_ne_R2 j _ (hfCyc_spec j).1 bStar hbS gStar hgSb h.symm
    simp only [cpCol, dite_eq_right h1, dite_eq_right h2, true_or, ite_true]
  have hc_hB : cpCol hB = c0 := by
    have h1 : ¬ (∃ j : Fin k, hB = eY0 (nxt j)) := fun ⟨j, h⟩ => hR3_ne_R2 (nxt j) _ (heY0_spec (nxt j)).1 b1 hb1 hB hBb1 h.symm
    have h2 : ¬ (∃ j : Fin k, hB = fCyc j) := fun ⟨j, h⟩ => hR3_ne_R2 j _ (hfCyc_spec j).1 b1 hb1 hB hBb1 h.symm
    simp only [cpCol, dite_eq_right h1, dite_eq_right h2, or_true, ite_true]
  have hc_b : ∀ b ∈ R2r, cpCol (fLine b) = fcol b := fun b hb => by
    have h1 : ¬ (∃ j : Fin k, fLine b = eY0 (nxt j)) := fun ⟨j, h⟩ => hR3_ne_R2 (nxt j) _ (heY0_spec (nxt j)).1 b (mem_of_mem_erase (mem_of_mem_erase hb)) _ (hfLine b hb).1 h.symm
    have h2 : ¬ (∃ j : Fin k, fLine b = fCyc j) := fun ⟨j, h⟩ => hR3_ne_R2 j _ (hfCyc_spec j).1 b (mem_of_mem_erase (mem_of_mem_erase hb)) _ (hfLine b hb).1 h.symm
    have h3 : ¬ (fLine b = gStar ∨ fLine b = hB) := by rintro (h | h); exact (hfL_negh b hb).1 h; exact (hfL_negh b hb).2 h
    have hex : ∃ b' ∈ R2r, fLine b = fLine b' := ⟨b, hb, rfl⟩
    simp only [cpCol, dite_eq_right h1, dite_eq_right h2, ite_eq_right h3, dite_eq_left hex]
    rw [hfL_inj _ (Classical.choose_spec hex).1 b hb (Classical.choose_spec hex).2.symm]
  have hCcp_cases : ∀ M ∈ Ccp, (∃ i : Fin k, M = eY0 (nxt i)) ∨ (∃ i : Fin k, M = fCyc i) ∨
      M = gStar ∨ M = hB ∨ (∃ b ∈ R2r, M = fLine b) := fun M hM => by
    rcases mem_union.1 hM with h12 | h3
    · rcases mem_union.1 h12 with h1 | h2
      · obtain ⟨j, _, rfl⟩ := mem_image.1 h1; obtain ⟨i, rfl⟩ := hnxt_bij j; exact Or.inl ⟨i, rfl⟩
      · obtain ⟨i, _, rfl⟩ := mem_image.1 h2; exact Or.inr (Or.inl ⟨i, rfl⟩)
    · rcases mem_insert.1 h3 with rfl | h3; exact Or.inr (Or.inr (Or.inl rfl))
      rcases mem_insert.1 h3 with rfl | h3; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      obtain ⟨b, hb, rfl⟩ := mem_image.1 h3; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b, hb, rfl⟩)))
  refine ⟨Ccp, cpCol,
    fun M hM => by
      rcases hCcp_cases M hM with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | rfl | ⟨b, hb, rfl⟩
      · exact (mem_thru.1 (heY0_spec (nxt i)).1).1
      · exact (mem_thru.1 (hfCyc_spec i).1).1
      · exact (mem_thru.1 hgSb).1
      · exact (mem_thru.1 hBb1).1
      · exact (mem_thru.1 (hfLine b hb).1).1,
    fun M hM => by
      rcases hCcp_cases M hM with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hMg | hMh | ⟨b, hb, rfl⟩
      · rw [hc_eY0 i]; refine ⟨(heY0_spec i).2.1, fun h => ?_⟩
        have hw : wOf i ∈ ({y0, wOf (nxt i)} : Finset P) := (heY0_spec (nxt i)).2.2 ▸
          mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase (heY0_spec i).2.1))).2⟩
        rcases mem_insert.1 hw with h' | h'; exact ne_of_mem_erase (heY0_spec i).2.1 h'
        exact hnxt_ne i (hwOf_inj (nxt i) i (mem_singleton.1 h').symm)
      · rw [hc_fCyc i]; exact ⟨(heY0_spec i).2.1, (hfCyc_spec i).2.2.1⟩
      · rw [hMg, hc_gS]; exact ⟨(mem_sdiff.1 hc0Cf).1, hbS_notc0 gStar hgSb⟩
      · rw [hMh, hc_hB]; exact ⟨(mem_sdiff.1 hc0Cf).1, hc0nothB⟩
      · rw [hc_b b hb]; exact ⟨(mem_sdiff.1 (mem_of_mem_erase (hfmem b hb))).1, (hfLine b hb).2⟩,
    fun M hM N hN hne hEq => by
      have hcl : ∀ X ∈ Ccp, (((∃ i : Fin k, X = eY0 (nxt i) ∧ cpCol X = wOf i) ∨ (∃ i : Fin k, X = fCyc i ∧ cpCol X = wOf i)) ∧ cpCol X ∈ Wset) ∨
          ((X = gStar ∨ X = hB) ∧ cpCol X = c0) ∨ (∃ b ∈ R2r, X = fLine b ∧ cpCol X = fcol b) := fun X hX => by
        rcases hCcp_cases X hX with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hXg | hXh | ⟨b, hb, rfl⟩
        · exact Or.inl ⟨Or.inl ⟨i, rfl, hc_eY0 i⟩, hc_eY0 i ▸ mem_image.2 ⟨i, mem_univ _, rfl⟩⟩
        · exact Or.inl ⟨Or.inr ⟨i, rfl, hc_fCyc i⟩, hc_fCyc i ▸ mem_image.2 ⟨i, mem_univ _, rfl⟩⟩
        · exact Or.inr (Or.inl ⟨Or.inl hXg, hXg ▸ hc_gS⟩)
        · exact Or.inr (Or.inl ⟨Or.inr hXh, hXh ▸ hc_hB⟩)
        · exact Or.inr (Or.inr ⟨b, hb, rfl, hc_b b hb⟩)
      rcases hcl M hM with ⟨hM1, hMW⟩ | ⟨hM2, hcM⟩ | ⟨bm, hbm, rfl, hcM⟩ <;>
        rcases hcl N hN with ⟨hN1, hNW⟩ | ⟨hN2, hcN⟩ | ⟨bn, hbn, rfl, hcN⟩
      · rcases hM1 with ⟨im, rfl, hcM⟩ | ⟨im, rfl, hcM⟩ <;> rcases hN1 with ⟨in', rfl, hcN⟩ | ⟨in', rfl, hcN⟩
        · rw [hcM, hcN] at hEq; exact absurd (congrArg (fun j => eY0 (nxt j)) (hwOf_inj im in' hEq)) hne
        · rw [hcM, hcN] at hEq; have := hwOf_inj im in' hEq; subst this; exact (hdisj_cyc im).symm
        · rw [hcM, hcN] at hEq; have := hwOf_inj im in' hEq; subst this; exact hdisj_cyc im
        · rw [hcM, hcN] at hEq; exact absurd (congrArg fCyc (hwOf_inj im in' hEq)) hne
      · exact absurd (hcN ▸ hEq ▸ hMW) (mem_sdiff.1 hc0Cf).2
      · exact absurd (hcN ▸ hEq ▸ hMW) (mem_sdiff.1 (mem_of_mem_erase (hfmem bn hbn))).2
      · exact absurd (hcM ▸ hEq.symm ▸ hNW) (mem_sdiff.1 hc0Cf).2
      · rcases hM2 with hMg | hMh <;> rcases hN2 with hNg | hNh
        · exact absurd (hMg.trans hNg.symm) hne
        · rw [hMg, hNh]; exact hdisj_gh
        · rw [hMh, hNg]; exact hdisj_gh.symm
        · exact absurd (hMh.trans hNh.symm) hne
      · rw [hcM, hcN] at hEq; exact absurd hEq.symm (ne_of_mem_erase (hfmem bn hbn))
      · exact absurd (hcM ▸ hEq.symm ▸ hNW) (mem_sdiff.1 (mem_of_mem_erase (hfmem bm hbm))).2
      · rw [hcM, hcN] at hEq; exact absurd hEq (ne_of_mem_erase (hfmem bm hbm))
      · rw [hcM, hcN] at hEq; exact absurd (congrArg fLine (hfinj bm hbm bn hbn hEq)) hne,
    fun a ha => by
      let i : Fin k := eR3.symm ⟨a, ha⟩
      have hai : aOf i = a := congrArg Subtype.val (eR3.apply_symm_apply ⟨a, ha⟩)
      have hEq2 : Ccp ∩ thru (Anc F L) a = {eY0 i, fCyc i} := by
        ext M; simp only [mem_inter, mem_insert, mem_singleton]; constructor
        · rintro ⟨hMC, hMa⟩
          rcases hCcp_cases M hMC with ⟨j, rfl⟩ | ⟨j, rfl⟩ | hMg | hMh | ⟨b, hb, rfl⟩
          · exact Or.inl (congrArg eY0 (haOf_inj (nxt j) i (hAnc_uniq _ (mem_thru.1 hMa).1 _ _
              (mem_filter.1 (haOf (nxt j))).1 (mem_filter.1 (haOf i)).1 (mem_thru.1 (heY0_spec (nxt j)).1).2 (hai ▸ (mem_thru.1 hMa).2))))
          · exact Or.inr (congrArg fCyc (haOf_inj j i (hAnc_uniq _ (mem_thru.1 hMa).1 _ _
              (mem_filter.1 (haOf j)).1 (mem_filter.1 (haOf i)).1 (mem_thru.1 (hfCyc_spec j).1).2 (hai ▸ (mem_thru.1 hMa).2))))
          · exact absurd rfl (hR3_ne_R2 i gStar (hai.symm ▸ hMg ▸ hMa) bStar hbS gStar hgSb)
          · exact absurd rfl (hR3_ne_R2 i hB (hai.symm ▸ hMh ▸ hMa) b1 hb1 hB hBb1)
          · exact absurd rfl (hR3_ne_R2 i (fLine b) (hai.symm ▸ hMa) b (mem_of_mem_erase (mem_of_mem_erase hb)) (fLine b) (hfLine b hb).1)
        · rintro (rfl | rfl)
          · exact ⟨mem_union_left _ (mem_union_left _ (mem_image.2 ⟨i, mem_univ _, rfl⟩)), hai ▸ (heY0_spec i).1⟩
          · exact ⟨mem_union_left _ (mem_union_right _ (mem_image.2 ⟨i, mem_univ _, rfl⟩)), hai ▸ (hfCyc_spec i).1⟩
      rw [hEq2, card_pair (hfCyc_spec i).2.1.symm],
    fun b hb => by
      by_cases h1 : b = bStar
      · rw [h1]
        have hEq1 : Ccp ∩ thru (Anc F L) bStar = {gStar} := by
          ext M; simp only [mem_inter, mem_singleton]; constructor
          · rintro ⟨hMC, hMb⟩
            rcases hCcp_cases M hMC with ⟨j, rfl⟩ | ⟨j, rfl⟩ | hMg | hMh | ⟨b', hb', rfl⟩
            · exact absurd rfl (hR3_ne_R2 (nxt j) _ (heY0_spec (nxt j)).1 bStar hbS _ hMb)
            · exact absurd rfl (hR3_ne_R2 j _ (hfCyc_spec j).1 bStar hbS _ hMb)
            · exact hMg
            · exact absurd (hAnc_uniq hB (mem_thru.1 hBb1).1 bStar b1 (mem_filter.1 hbS).1 (mem_filter.1 hb1).1 (hMh ▸ (mem_thru.1 hMb).2) (mem_thru.1 hBb1).2) hbS1
            · exact absurd (hAnc_uniq _ (mem_thru.1 hMb).1 b' bStar (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb'))).1 (mem_filter.1 hbS).1
                (mem_thru.1 (hfLine b' hb').1).2 (mem_thru.1 hMb).2) (ne_of_mem_erase (mem_of_mem_erase hb'))
          · rintro rfl; exact ⟨mem_union_right _ (mem_insert_self _ _), hgSb⟩
        rw [hEq1, card_singleton]
      by_cases h2 : b = b1
      · rw [h2]
        have hEq1 : Ccp ∩ thru (Anc F L) b1 = {hB} := by
          ext M; simp only [mem_inter, mem_singleton]; constructor
          · rintro ⟨hMC, hMb⟩
            rcases hCcp_cases M hMC with ⟨j, rfl⟩ | ⟨j, rfl⟩ | hMg | hMh | ⟨b', hb', rfl⟩
            · exact absurd rfl (hR3_ne_R2 (nxt j) _ (heY0_spec (nxt j)).1 b1 hb1 _ hMb)
            · exact absurd rfl (hR3_ne_R2 j _ (hfCyc_spec j).1 b1 hb1 _ hMb)
            · exact absurd (hAnc_uniq gStar (mem_thru.1 hgSb).1 bStar b1 (mem_filter.1 hbS).1 (mem_filter.1 hb1).1 (mem_thru.1 hgSb).2 (hMg ▸ (mem_thru.1 hMb).2)) hbS1
            · exact hMh
            · exact absurd (hAnc_uniq _ (mem_thru.1 hMb).1 b' b1 (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb'))).1 (mem_filter.1 hb1).1
                (mem_thru.1 (hfLine b' hb').1).2 (mem_thru.1 hMb).2) (ne_of_mem_erase hb')
          · rintro rfl; exact ⟨mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _)), hBb1⟩
        rw [hEq1, card_singleton]
      · have hbr : b ∈ R2r := mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hb⟩⟩
        have hEq1 : Ccp ∩ thru (Anc F L) b = {fLine b} := by
          ext M; simp only [mem_inter, mem_singleton]; constructor
          · rintro ⟨hMC, hMb⟩
            rcases hCcp_cases M hMC with ⟨j, rfl⟩ | ⟨j, rfl⟩ | hMg | hMh | ⟨b', hb', rfl⟩
            · exact absurd rfl (hR3_ne_R2 (nxt j) _ (heY0_spec (nxt j)).1 b hb _ hMb)
            · exact absurd rfl (hR3_ne_R2 j _ (hfCyc_spec j).1 b hb _ hMb)
            · exact absurd (hAnc_uniq gStar (mem_thru.1 hgSb).1 b bStar (mem_filter.1 hb).1 (mem_filter.1 hbS).1 (hMg ▸ (mem_thru.1 hMb).2) (mem_thru.1 hgSb).2) h1
            · exact absurd (hAnc_uniq hB (mem_thru.1 hBb1).1 b b1 (mem_filter.1 hb).1 (mem_filter.1 hb1).1 (hMh ▸ (mem_thru.1 hMb).2) (mem_thru.1 hBb1).2) h2
            · rw [hAnc_uniq _ (mem_thru.1 hMb).1 b' b (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hb'))).1 (mem_filter.1 hb).1
                (mem_thru.1 (hfLine b' hb').1).2 (mem_thru.1 hMb).2]
          · rintro rfl; exact ⟨mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_image.2 ⟨b, hbr, rfl⟩))), (hfLine b hbr).1⟩
        rw [hEq1, card_singleton]⟩

/-! ## 5. Universele assemblage voor `|S₆| = 1` (`build_s6_eq1`) -/

private theorem build_s6_eq1 {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {x0 : P} (hS6eq : S6 F L = {x0})
    (y0 : P) (hy0Y : y0 ∈ (univ \ L).erase x0)
    (M0 : Finset Line)
    (hM0_sub : M0 ⊆ (Out F L).filter (fun M => M \ L ⊆ (univ \ L).erase x0))
    (hM0_noty0 : ∀ M ∈ M0, y0 ∉ M)
    (hM0_pd : ∀ A ∈ M0, ∀ B ∈ M0, A ≠ B → Disjoint A B)
    (hM0_pi : ∀ y ∈ (univ \ L).erase x0, o F L y = 5 →
      (∃ a ∈ L.filter (fun a => r F L a = 2), ({a, y} : Line) ∈ F) → y = y0 ∨ ∃ M ∈ M0, y ∈ M)
    (Cg : Finset Line)
    (hCg_sub : Cg ⊆ (Hp F L).filter (fun M => M ≠ L ∧ M \ L ⊆ (univ \ L).erase x0) \ M0)
    (hCg_pd : ∀ A ∈ Cg, ∀ B ∈ Cg, A ≠ B → Disjoint A B)
    (Ccp : Finset Line) (cpCol : Line → P)
    (hCcp_anc : Ccp ⊆ Anc F L)
    (hCcp_disj_Cg : Disjoint Ccp Cg)
    (hcp_col : ∀ M ∈ Ccp, cpCol M ∈ ((univ \ L).erase x0).erase y0 ∧ cpCol M ∉ M)
    (hcp_proper : ∀ M ∈ Ccp, ∀ N ∈ Ccp, M ≠ N → cpCol M = cpCol N → Disjoint M N)
    (hcp_R3 : ∀ a ∈ L.filter (fun a => r F L a = 3), (Ccp ∩ thru (Anc F L) a).card = 2)
    (hcp_R2 : ∀ b ∈ L.filter (fun a => r F L a = 2), (Ccp ∩ thru (Anc F L) b).card = 1)
    (hD6_cov : u F L > 0 → ∀ x ∈ D6 F L, x = x0 ∨ x = y0 ∨ (∃ M ∈ M0, x ∈ M) ∨ (∃ N ∈ Cg, x ∈ N))
    (hGpm_card : u F L > 0 → u F L ≤ ((univ \ L).filter (fun x =>
      (∀ N ∈ Cg, x ∉ N) ∧ (x ∈ D6 F L → x = x0 ∨ x = y0 ∨ ∃ M ∈ M0, x ∈ M))).card) :
    EFL13Completion.Colorable F := by
  classical
  have hx0S : x0 ∈ S6 F L := hS6eq ▸ mem_singleton_self x0
  have hx0X : x0 ∈ univ \ L := (filter_subset _ _) hx0S
  let Y := (univ \ L).erase x0
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem hx0X, card_outside_seven h6]
  let Y5 := Y.erase y0
  have hY5 : Y5.card = 5 := by rw [card_erase_of_mem hy0Y, hY6]
  let HY := (Hp F L).filter (fun M => M ≠ L ∧ M \ L ⊆ Y)
  have hM0_out : ∀ M ∈ M0, M ∈ Out F L := fun M hM => (mem_filter.1 (hM0_sub hM)).1
  have hM0_HY : ∀ M ∈ M0, M ∈ HY := fun M hM => by
    have hO := hM0_out M hM; have h2 := two_sdiff g (mem_union_right _ hO)
    exact mem_filter.2 ⟨out_subset_hp g hO, fun h => by rw [h, sdiff_self] at h2; simp at h2, (mem_filter.1 (hM0_sub hM)).2⟩
  have hCcp_HY : ∀ M ∈ Ccp, M ∈ HY := fun M hM => s6_eq1_anc_in_HY g h6 hx0S (hCcp_anc hM)
  have hCcp_disj_M0 : Disjoint Ccp M0 := disjoint_left.2 fun M h1 h2 =>
    disjoint_left.1 anc_disjoint_out (hCcp_anc h1) (hM0_out M h2)
  let Hrem := HY \ (M0 ∪ Ccp ∪ Cg)
  have hHrem_r2 : ∀ a ∈ L, (Hrem.filter (fun M => a ∈ M)).card ≤ 2 := fun a haL => by
    have hsubA : Hrem.filter (fun M => a ∈ M) ⊆ thru (Anc F L) a \ (Ccp ∩ thru (Anc F L) a) := by
      intro M hM; obtain ⟨hMrem, haM⟩ := mem_filter.1 hM
      obtain ⟨hMHY, hnot⟩ := mem_sdiff.1 hMrem
      have hMA : M ∈ Anc F L := by
        rcases hp_cases (mem_filter.1 hMHY).1 with h | hA | hO
        · exact absurd h (mem_filter.1 hMHY).2.1
        · exact hA
        · exact absurd haL (disjoint_left.1 (mem_filter.1 hO).2 haM)
      exact mem_sdiff.2 ⟨mem_thru.2 ⟨hMA, haM⟩, fun h => hnot (mem_union_left _ (mem_union_right _ (mem_inter.1 h).1))⟩
    have hle := card_le_card hsubA
    rw [card_sdiff_of_subset inter_subset_right] at hle
    have hr3 := s6_eq1_r_le3 g h6 hS6eq haL
    by_cases h3 : r F L a = 3
    · have h2 := hcp_R3 a (mem_filter.2 ⟨haL, h3⟩); unfold r at h3; omega
    · unfold r at hr3 h3; omega
  obtain ⟨c6, hc6⟩ := hp_sub_r2_six_colorable g hL h6 hx0X Hrem
    (fun M hM => (mem_filter.1 (mem_sdiff.1 hM).1).1)
    (fun M hM => (mem_filter.1 (mem_sdiff.1 hM).1).2.1)
    (fun M hM => (mem_filter.1 (mem_sdiff.1 hM).1).2.2) hHrem_r2
  let e5 : Fin 5 ≃ ↥Y5 := (Y5.equivFin.trans (finCongr hY5)).symm
  let colOf (y : P) : Fin 13 :=
    if h : y ∈ Y5 then ⟨(e5.symm ⟨y, h⟩).val + 1, by omega⟩ else 0
  have hcolOf_range : ∀ y ∈ Y5, 1 ≤ (colOf y).val ∧ (colOf y).val ≤ 5 := fun y hy => by
    simp only [colOf, dite_eq_left hy]; have := (e5.symm ⟨y, hy⟩).isLt; omega
  have hcolOf_inj : ∀ y1 ∈ Y5, ∀ y2 ∈ Y5, colOf y1 = colOf y2 → y1 = y2 := fun y1 h1 y2 h2 hEq => by
    simp only [colOf, dite_eq_left h1, dite_eq_left h2] at hEq
    have hv : e5.symm ⟨y1, h1⟩ = e5.symm ⟨y2, h2⟩ := Fin.ext (by have := Fin.ext_iff.1 hEq; dsimp at this; omega)
    exact congrArg Subtype.val (e5.symm.injective hv)
  -- Kleuring c0: 0 op L, {x0, y0}, M0; 1..5 op {x0, y} (y ∈ Y5) en Ccp; 6..11 op Hrem; 12 op Cg!
  let c0 : Line → Fin 13 := fun M =>
    if M = L ∨ M = {x0, y0} ∨ M ∈ M0 then 0
    else if M ∈ Cg then 12
    else if M ∈ Ccp then colOf (cpCol M)
    else if hyM : ∃ y ∈ Y5, M = {x0, y} then colOf (Classical.choose hyM)
    else ⟨(c6 M).val + 6, by omega⟩
  have hnot_x0_HY : ∀ M ∈ HY, x0 ∉ M := fun M hM hxM =>
    ne_of_mem_erase ((mem_filter.1 hM).2.2 (mem_sdiff.2 ⟨hxM, (mem_s6.1 hx0S).1⟩)) rfl
  have hnot_pair_HY : ∀ M ∈ HY, ∀ y ∈ Y, M ≠ {x0, y} := fun M hM _ _ h => hnot_x0_HY M hM (h ▸ mem_insert_self _ _)
  have hc_L : c0 L = 0 := by simp [c0]
  have hc_x0y0 : c0 {x0, y0} = 0 := by simp [c0]
  have hc_M0 : ∀ M ∈ M0, c0 M = 0 := fun M hM => by simp [c0, hM]
  have hc_Cg : ∀ M ∈ Cg, c0 M = 12 := fun M hM => by
    have hMHY := (mem_sdiff.1 (hCg_sub hM)).1; have hnotM0 := (mem_sdiff.1 (hCg_sub hM)).2
    simp [c0, (mem_filter.1 hMHY).2.1, hnot_pair_HY M hMHY y0 hy0Y, hnotM0, hM]
  have hc_Ccp : ∀ M ∈ Ccp, c0 M = colOf (cpCol M) := fun M hM => by
    have hMHY := hCcp_HY M hM
    simp [c0, (mem_filter.1 hMHY).2.1, hnot_pair_HY M hMHY y0 hy0Y,
      disjoint_left.1 hCcp_disj_M0 hM, disjoint_left.1 hCcp_disj_Cg hM, hM]
  have hc_pair : ∀ y ∈ Y5, c0 {x0, y} = colOf y := fun y hy => by
    have hyx : y ≠ x0 := ne_of_mem_erase (mem_of_mem_erase hy)
    have hyy0 : y ≠ y0 := ne_of_mem_erase hy
    have hneL : ({x0, y} : Line) ≠ L := fun h => (mem_s6.1 hx0S).1 (h ▸ mem_insert_self _ _)
    have hney0 : ({x0, y} : Line) ≠ {x0, y0} := fun h => by
      have hm : y ∈ ({x0, y0} : Finset P) := h ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.1 hm with h' | h'; exact hyx h'; exact hyy0 (mem_singleton.1 h')
    have hnotM0 : ({x0, y} : Line) ∉ M0 := fun h => hnot_pair_HY _ (hM0_HY _ h) y (mem_of_mem_erase hy) rfl
    have hnotCg : ({x0, y} : Line) ∉ Cg := fun h => hnot_pair_HY _ (mem_sdiff.1 (hCg_sub h)).1 y (mem_of_mem_erase hy) rfl
    have hnotCcp : ({x0, y} : Line) ∉ Ccp := fun h => hnot_pair_HY _ (hCcp_HY _ h) y (mem_of_mem_erase hy) rfl
    have hex : ∃ z ∈ Y5, ({x0, y} : Line) = {x0, z} := ⟨y, hy, rfl⟩
    simp only [c0, hneL, hney0, hnotM0, hnotCg, hnotCcp, or_self, ite_false, dite_eq_left hex]
    have hEq : Classical.choose hex = y := by
      let z := Classical.choose hex; have hzs : z ∈ Y5 ∧ ({x0, y} : Line) = {x0, z} := Classical.choose_spec hex
      have hm : z ∈ ({x0, y} : Finset P) := by rw [hzs.2]; exact mem_insert_of_mem (mem_singleton_self z)
      rcases mem_insert.1 hm with h | h; exact absurd h (ne_of_mem_erase (mem_of_mem_erase hzs.1)); exact mem_singleton.1 h
    rw [hEq]
  have hc_Hrem : ∀ M ∈ Hrem, c0 M = ⟨(c6 M).val + 6, by omega⟩ := fun M hM => by
    obtain ⟨hMHY, hnot⟩ := mem_sdiff.1 hM
    have hnotM0 : M ∉ M0 := fun h => hnot (mem_union_left _ (mem_union_left _ h))
    have hnotCcp : M ∉ Ccp := fun h => hnot (mem_union_left _ (mem_union_right _ h))
    have hnotCg : M ∉ Cg := fun h => hnot (mem_union_right _ h)
    have hnotP : ¬ (∃ y ∈ Y5, M = {x0, y}) := fun ⟨y, hy, h⟩ => hnot_pair_HY M hMHY y (mem_of_mem_erase hy) h
    simp only [c0, (mem_filter.1 hMHY).2.1, hnot_pair_HY M hMHY y0 hy0Y, hnotM0, hnotCg, hnotCcp, or_self, ite_false, dite_eq_right hnotP]
  have hHp_part : ∀ M ∈ Hp F L, M = L ∨ M = {x0, y0} ∨ M ∈ M0 ∨ M ∈ Cg ∨ M ∈ Ccp ∨ (∃ y ∈ Y5, M = {x0, y}) ∨ M ∈ Hrem := fun M hM => by
    by_cases hML : M = L; · exact Or.inl hML
    by_cases hxM : x0 ∈ M
    · obtain ⟨y, hy, rfl⟩ := s6_line_eq_pair g hL h6 hx0S hM hxM
      by_cases hyy0 : y = y0; · exact Or.inr (Or.inl (by rw [hyy0]))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, mem_erase.2 ⟨hyy0, hy⟩, rfl⟩)))))
    · have hMHY : M ∈ HY := mem_filter.2 ⟨hM, hML, fun z hz => mem_erase.2 ⟨fun h => hxM (h ▸ (mem_sdiff.1 hz).1), mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩⟩⟩
      by_cases hMM0 : M ∈ M0; · exact Or.inr (Or.inr (Or.inl hMM0))
      by_cases hMCg : M ∈ Cg; · exact Or.inr (Or.inr (Or.inr (Or.inl hMCg)))
      by_cases hMCcp : M ∈ Ccp; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hMCcp))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_sdiff.2 ⟨hMHY, by simp [hMM0, hMCcp, hMCg]⟩))))))
  -- 4-klassen properness ({0}, {1..5}, {6..11}, {12}):
  have hproper : ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c0 M ≠ c0 N := by
    have hdisj_L_p0 : Disjoint L ({x0, y0} : Line) := disjoint_left.2 fun z hzL hzP => by
      rcases mem_insert.1 hzP with rfl | h; exact (mem_s6.1 hx0S).1 hzL; exact (mem_sdiff.1 (mem_of_mem_erase hy0Y)).2 ((mem_singleton.1 h) ▸ hzL)
    have hdisj_p0_M0 : ∀ M ∈ M0, Disjoint ({x0, y0} : Line) M := fun M hM => disjoint_left.2 fun z hzP hzM => by
      rcases mem_insert.1 hzP with rfl | h; exact hnot_x0_HY M (hM0_HY M hM) hzM; exact hM0_noty0 M hM ((mem_singleton.1 h) ▸ hzM)
    have hvb : ∀ M ∈ Hp F L,
        ((M = L ∨ M = {x0, y0} ∨ M ∈ M0) ∧ (c0 M).val = 0) ∨
        ((M ∈ Ccp ∨ ∃ y ∈ Y5, M = {x0, y}) ∧ 1 ≤ (c0 M).val ∧ (c0 M).val ≤ 5) ∨
        (M ∈ Hrem ∧ 6 ≤ (c0 M).val ∧ (c0 M).val ≤ 11) ∨
        (M ∈ Cg ∧ (c0 M).val = 12) := fun M hM => by
      rcases hHp_part M hM with rfl | rfl | hMM0 | hMCg | hMCcp | ⟨y, hy, rfl⟩ | hMrem
      · exact Or.inl ⟨Or.inl rfl, by rw [hc_L]; rfl⟩
      · exact Or.inl ⟨Or.inr (Or.inl rfl), by rw [hc_x0y0]; rfl⟩
      · exact Or.inl ⟨Or.inr (Or.inr hMM0), by rw [hc_M0 M hMM0]; rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hMCg, by rw [hc_Cg M hMCg]; rfl⟩))
      · exact Or.inr (Or.inl ⟨Or.inl hMCcp, by rw [hc_Ccp M hMCcp]; exact hcolOf_range _ (hcp_col M hMCcp).1⟩)
      · exact Or.inr (Or.inl ⟨Or.inr ⟨y, hy, rfl⟩, by rw [hc_pair y hy]; exact hcolOf_range y hy⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hMrem, by rw [hc_Hrem M hMrem]; dsimp; have := (c6 M).isLt; omega⟩))
    intro M hM N hN hne hnd hEq
    have hvEq := congrArg Fin.val hEq
    rcases hvb M hM with ⟨hM0, hMv⟩ | ⟨hM1, hMv1, hMv5⟩ | ⟨hM2, hMv6, hMv11⟩ | ⟨hM3, hMv⟩ <;>
      rcases hvb N hN with ⟨hN0, hNv⟩ | ⟨hN1, hNv1, hNv5⟩ | ⟨hN2, hNv6, hNv11⟩ | ⟨hN3, hNv⟩
    · rcases hM0 with rfl | rfl | hMM0 <;> rcases hN0 with rfl | rfl | hNM0
      · exact hne rfl
      · exact hnd hdisj_L_p0
      · exact hnd (mem_filter.1 (hM0_out N hNM0)).2.symm
      · exact hnd hdisj_L_p0.symm
      · exact hne rfl
      · exact hnd (hdisj_p0_M0 N hNM0)
      · exact hnd (mem_filter.1 (hM0_out M hMM0)).2
      · exact hnd (hdisj_p0_M0 M hMM0).symm
      · exact hnd (hM0_pd M hMM0 N hNM0 hne)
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
        rcases mem_insert.1 hpN with rfl | h
        · exact hnot_x0_HY M (hCcp_HY M hMC) hpM
        · exact (hcp_col M hMC).2 (hcEq ▸ (mem_singleton.1 h) ▸ hpM)
      · rw [hc_pair ym hym, hc_Ccp N hNC] at hEq
        have hcEq := hcolOf_inj ym hym _ (hcp_col N hNC).1 hEq
        obtain ⟨p, hpM, hpN⟩ := not_disjoint_iff.1 hnd
        rcases mem_insert.1 hpM with rfl | h
        · exact hnot_x0_HY N (hCcp_HY N hNC) hpN
        · exact (hcp_col N hNC).2 (hcEq.symm ▸ (mem_singleton.1 h) ▸ hpN)
      · rw [hc_pair ym hym, hc_pair yn hyn] at hEq
        exact hne (congrArg (fun z => ({x0, z} : Line)) (hcolOf_inj ym hym yn hyn hEq))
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
    · exact hnd (hCg_pd M hM3 N hN3 hne)
  -- Hulplemma's voor kleur 0 en kleur 12:
  have hcol0_of : ∀ x ∉ L, (x = x0 ∨ x = y0 ∨ ∃ M ∈ M0, x ∈ M) → (0 : Fin 13) ∈ cols F L c0 x := fun x _ h => by
    have hO0 := s6_pair_out g hL h6 hx0S (mem_sdiff.1 (mem_of_mem_erase hy0Y)).2 (ne_of_mem_erase hy0Y).symm
    rcases h with hx0 | hy0 | ⟨M, hM, hxM⟩
    · rw [hx0]; exact mem_image.2 ⟨({x0, y0} : Line), mem_thru.2 ⟨out_subset_hp g hO0, mem_insert_self _ _⟩, hc_x0y0⟩
    · rw [hy0]; exact mem_image.2 ⟨({x0, y0} : Line), mem_thru.2 ⟨out_subset_hp g hO0, mem_insert_of_mem (mem_singleton_self _)⟩, hc_x0y0⟩
    · exact mem_image.2 ⟨M, mem_thru.2 ⟨(mem_filter.1 (hM0_HY M hM)).1, hxM⟩, hc_M0 M hM⟩
  have hno12_of : ∀ x : P, (∀ N ∈ Cg, x ∉ N) → (12 : Fin 13) ∉ cols F L c0 x := fun x hnot h12 => by
    obtain ⟨M, hM, hMc⟩ := mem_image.1 h12
    rcases hHp_part M (mem_thru.1 hM).1 with rfl | rfl | hMM0 | hMCg | hMCcp | ⟨y, hy, rfl⟩ | hMrem
    · rw [hc_L] at hMc; exact absurd hMc (by decide)
    · rw [hc_x0y0] at hMc; exact absurd hMc (by decide)
    · rw [hc_M0 M hMM0] at hMc; exact absurd hMc (by decide)
    · exact hnot M hMCg (mem_thru.1 hM).2
    · rw [hc_Ccp M hMCcp] at hMc; have := hcolOf_range _ (hcp_col M hMCcp).1; have := congrArg Fin.val hMc; dsimp at this; omega
    · rw [hc_pair y hy] at hMc; have := hcolOf_range y hy; have := congrArg Fin.val hMc; dsimp at this; omega
    · rw [hc_Hrem M hMrem] at hMc; have := (c6 M).isLt; have := congrArg Fin.val hMc; dsimp at this; omega
  -- Constructie van pm:
  have hex_pm : ∃ pm : P → P, (∀ a ∈ Unused F L, pm a ∉ L) ∧
      (∀ a ∈ Unused F L, ∀ b ∈ Unused F L, pm a = pm b → a = b) ∧
      (∀ a ∈ Unused F L, (12 : Fin 13) ∉ cols F L c0 (pm a)) ∧
      (∀ a ∈ Unused F L, (thru (Anc F L) (pm a)).card + o F L (pm a) = 6 → (0 : Fin 13) ∈ cols F L c0 (pm a)) := by
    by_cases hu0 : u F L = 0
    · have hE : Unused F L = ∅ := card_eq_zero.1 (by rw [unused_card_eq_u h6, hu0])
      exact ⟨id, fun a ha => absurd (hE ▸ ha) (notMem_empty _), fun a ha => absurd (hE ▸ ha) (notMem_empty _),
        fun a ha => absurd (hE ▸ ha) (notMem_empty _), fun a ha => absurd (hE ▸ ha) (notMem_empty _)⟩
    · refine exists_pm_of_good_set h6 c0 12 ((univ \ L).filter (fun x =>
        (∀ N ∈ Cg, x ∉ N) ∧ (x ∈ D6 F L → x = x0 ∨ x = y0 ∨ ∃ M ∈ M0, x ∈ M)))
        (filter_subset _ _) (hGpm_card (by omega))
        (fun x hx => hno12_of x (mem_filter.1 hx).2.1)
        (fun x hx hd => hcol0_of x (mem_sdiff.1 (mem_filter.1 hx).1).2 ((mem_filter.1 hx).2.2 (mem_filter.2 ⟨(mem_filter.1 hx).1, hd⟩)))
  obtain ⟨pm, hpmX, hpminj, hG1, hG2⟩ := hex_pm
  refine colorable_of_assemble6 g hL h6 c0 hc_L hproper 12 (by decide) pm hpmX hpminj hG1 hG2 ?_ ?_
  · intro hu_ne x hxL hd6
    have hu_pos : 0 < u F L := by rw [← unused_card_eq_u h6]; exact card_pos.2 hu_ne
    have hxD6 : x ∈ D6 F L := mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hxL⟩, hd6⟩
    rcases hD6_cov hu_pos x hxD6 with h0 | h0 | h0 | ⟨N, hNCg, hxN⟩
    · exact Or.inl (hcol0_of x hxL (Or.inl h0))
    · exact Or.inl (hcol0_of x hxL (Or.inr (Or.inl h0)))
    · exact Or.inl (hcol0_of x hxL (Or.inr (Or.inr h0)))
    · exact Or.inr (mem_image.2 ⟨N, mem_thru.2 ⟨(mem_filter.1 (mem_sdiff.1 (hCg_sub hNCg)).1).1, hxN⟩, hc_Cg N hNCg⟩)
  · intro a haL hra1 x hxL haxF
    have h0a : (0 : Fin 13) ∈ cols F L c0 a := mem_image.2 ⟨L, mem_thru.2 ⟨mem_filter.2 ⟨hL, Or.inl rfl⟩, haL⟩, hc_L⟩
    have hra3 := s6_eq1_r_le3 g h6 hS6eq haL
    by_cases hxx0 : x = x0
    · rw [hxx0]
      have ho6 : o F L x0 = 6 := (mem_s6.1 hx0S).2
      have h0in : (0 : Fin 13) ∈ cols F L c0 a ∩ cols F L c0 x0 := mem_inter.2 ⟨h0a, hcol0_of x0 (mem_s6.1 hx0S).1 (Or.inl rfl)⟩
      have hcp_in : ∀ M ∈ Ccp ∩ thru (Anc F L) a, c0 M ∈ cols F L c0 a ∩ cols F L c0 x0 ∧ c0 M ≠ 0 := fun M hM => by
        obtain ⟨hMC, hMa⟩ := mem_inter.1 hM
        have hcy := (hcp_col M hMC).1
        have hca : c0 M ∈ cols F L c0 a := mem_image.2 ⟨M, mem_thru.2 ⟨(mem_filter.1 (hCcp_HY M hMC)).1, (mem_thru.1 hMa).2⟩, rfl⟩
        have hOx := s6_pair_out g hL h6 hx0S (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase hcy))).2 (ne_of_mem_erase (mem_of_mem_erase hcy)).symm
        have hcx : c0 M ∈ cols F L c0 x0 := mem_image.2 ⟨{x0, cpCol M}, mem_thru.2 ⟨out_subset_hp g hOx, mem_insert_self _ _⟩,
          by rw [hc_pair _ hcy, hc_Ccp M hMC]⟩
        have hne0 : c0 M ≠ 0 := fun h => by
          rw [hc_Ccp M hMC] at h; have := hcolOf_range _ hcy; have := congrArg Fin.val h; dsimp at this; omega
        exact ⟨mem_inter.2 ⟨hca, hcx⟩, hne0⟩
      by_cases h1 : r F L a = 1
      · have : 1 ≤ (cols F L c0 a ∩ cols F L c0 x0).card := card_pos.2 ⟨0, h0in⟩; omega
      by_cases h2 : r F L a = 2
      · obtain ⟨M, hM⟩ := card_pos.1 (by rw [hcp_R2 a (mem_filter.2 ⟨haL, h2⟩)]; omega : 0 < (Ccp ∩ thru (Anc F L) a).card)
        have hm := hcp_in M hM
        have h2c : 2 ≤ (cols F L c0 a ∩ cols F L c0 x0).card := by
          rw [← card_pair hm.2.symm]; apply card_le_card; intro z hz
          rcases mem_insert.1 hz with rfl | hz; exact h0in; rw [mem_singleton.1 hz]; exact hm.1
        omega
      · have h3 : r F L a = 3 := by omega
        obtain ⟨M1, hM1, M2, hM2, hne12⟩ := one_lt_card.1 (by rw [hcp_R3 a (mem_filter.2 ⟨haL, h3⟩)]; omega : 1 < (Ccp ∩ thru (Anc F L) a).card)
        have hm1 := hcp_in M1 hM1; have hm2 := hcp_in M2 hM2
        have hcne12 : c0 M1 ≠ c0 M2 := hproper M1 (mem_filter.1 (hCcp_HY M1 (mem_inter.1 hM1).1)).1
          M2 (mem_filter.1 (hCcp_HY M2 (mem_inter.1 hM2).1)).1 hne12
          (not_disjoint_iff.2 ⟨a, (mem_thru.1 (mem_inter.1 hM1).2).2, (mem_thru.1 (mem_inter.1 hM2).2).2⟩)
        have h3c : 3 ≤ (cols F L c0 a ∩ cols F L c0 x0).card := by
          have hc3 : ({(0 : Fin 13), c0 M1, c0 M2} : Finset (Fin 13)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hm1.2.symm, hm2.2.symm]), card_pair hcne12]
          rw [← hc3]; apply card_le_card; intro z hz
          rcases mem_insert.1 hz with rfl | hz; exact h0in
          rcases mem_insert.1 hz with rfl | hz; exact hm1.1; rw [mem_singleton.1 hz]; exact hm2.1
        omega
    · have hxY : x ∈ Y := mem_erase.2 ⟨hxx0, mem_sdiff.2 ⟨mem_univ _, hxL⟩⟩
      have ho_le5 : o F L x ≤ 5 := by
        have hb := outside_budget g hxL; rw [card_outside_seven h6] at hb
        have hne6 : o F L x ≠ 6 := fun h => hxx0 (mem_singleton.1 (hS6eq ▸ mem_s6.2 ⟨hxL, h⟩))
        omega
      have hra_le2 : r F L a ≤ 2 := by
        by_contra hgt; have h3 : r F L a = 3 := by omega
        obtain ⟨hEqY, _, _⟩ := s6_eq1_r3_partition g h6 hx0S haL h3
        have hx' : x ∈ (univ \ L).erase x0 := hxY
        obtain ⟨M, hMa, hxM⟩ := mem_biUnion.1 (hEqY.symm ▸ hx')
        exact not_pair g (mem_thru.1 hMa).1 haL hxL (mem_thru.1 hMa).2 (mem_sdiff.1 hxM).1 haxF
      by_cases hsum6 : r F L a + o F L x ≤ 6
      · omega
      · have hra2 : r F L a = 2 := by omega
        have ho5 : o F L x = 5 := by omega
        have h0x : (0 : Fin 13) ∈ cols F L c0 x := by
          rcases hM0_pi x hxY ho5 ⟨a, mem_filter.2 ⟨haL, hra2⟩, haxF⟩ with h | h
          · exact hcol0_of x hxL (Or.inr (Or.inl h))
          · exact hcol0_of x hxL (Or.inr (Or.inr h))
        have h1 : 1 ≤ (cols F L c0 a ∩ cols F L c0 x).card := card_pos.2 ⟨0, mem_inter.2 ⟨h0a, h0x⟩⟩
        omega

/-! ## 6. Hoofdstelling voor Tak I (deel 2): `|S₆| = 1` volledig gesloten -/

/-- **Hoofdstelling voor `|S₆| = 1`:** elke lineaire ruimte op 13 punten met 6-lijn `L ∈ F` en
uniek graad-6 buitenpunt `S6 F L = {x0}` is 13-kleurbaar. -/
theorem s6_eq1_colorable {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {x0 : P} (hS6eq : S6 F L = {x0}) :
    EFL13Completion.Colorable F := by
  classical
  have hx0S : x0 ∈ S6 F L := hS6eq ▸ mem_singleton_self x0
  have hx0X : x0 ∈ univ \ L := (filter_subset _ _) hx0S
  let Y := (univ \ L).erase x0
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem hx0X, card_outside_seven h6]
  let HY := (Hp F L).filter (fun M => M ≠ L ∧ M \ L ⊆ Y)
  let OutY := (Out F L).filter (fun M => M \ L ⊆ Y)
  let R3 := L.filter (fun a => r F L a = 3)
  let R2 := L.filter (fun a => r F L a = 2)
  let Used := L.filter (fun a => 0 < r F L a)
  let PiY := Y.filter (fun y => o F L y = 5 ∧ ∃ a ∈ R2, ({a, y} : Line) ∈ F)
  have hPiY_le4 : PiY.card ≤ 4 := s6_eq1_piY_card_le_four g hL h6 hx0S
  have hR32_disj : Disjoint R3 R2 := disjoint_left.2 fun a h1 h2 => by
    have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2; omega
  have hR32_sub_U : R3 ∪ R2 ⊆ Used := union_subset
    (fun a ha => mem_filter.2 ⟨(mem_filter.1 ha).1, by have := (mem_filter.1 ha).2; omega⟩)
    (fun a ha => mem_filter.2 ⟨(mem_filter.1 ha).1, by have := (mem_filter.1 ha).2; omega⟩)
  have hUsed_card : Used.card = 6 - u F L := by
    have hle : (L.filter (fun a => 0 < r F L a)).card ≤ 6 := (card_le_card (filter_subset _ _)).trans_eq h6
    dsimp only [Used]; unfold u; omega
  have hu_le6 : u F L ≤ 6 := by unfold u; omega
  have hR32_le_U : R3.card + R2.card ≤ Used.card := by
    rw [← card_union_of_disjoint hR32_disj]; exact card_le_card hR32_sub_U
  -- 1. Als u = 6, dan Used = ∅ ⇒ K = 0 ⇒ k0_colorable!
  by_cases hu6 : u F L = 6
  · have hK0 : K F L = 0 := k_eq_zero_of_r_le_one g h6 fun a haL => by
      by_contra hgt
      have hpos : 0 < Used.card := card_pos.2 ⟨a, mem_filter.2 ⟨haL, by omega⟩⟩
      omega
    exact k0_colorable g hL h6 hK0
  -- 2. Als u = 0: geen Cg of Gpm nodig!
  by_cases hu0 : u F L = 0
  · have hR3_le4 : R3.card ≤ 4 := by
      by_contra hgt; have h5 : 5 ≤ R3.card := by omega
      have hsr := s6_eq1_sum_r_eq_anc g hL
      have hU6 : Used.card = 6 := by omega
      have h16 : 16 ≤ (Anc F L).card := by
        have hdiff : (Used \ R3).card = 6 - R3.card := by
          rw [card_sdiff_of_subset (fun a ha => mem_filter.2 ⟨(mem_filter.1 ha).1, by have := (mem_filter.1 ha).2; omega⟩), hU6]
        have hleU : ∑ a ∈ Used, r F L a ≤ ∑ a ∈ L, r F L a := sum_le_sum_of_subset (filter_subset _ _)
        have hsp : ∑ a ∈ Used, r F L a = ∑ a ∈ R3, r F L a + ∑ a ∈ Used \ R3, r F L a := by
          rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset
            (fun a ha => mem_filter.2 ⟨(mem_filter.1 ha).1, by have := (mem_filter.1 ha).2; omega⟩)]
        have hs1 : ∑ a ∈ R3, r F L a = 3 * R3.card := by
          have hc : ∑ a ∈ R3, r F L a = ∑ _a ∈ R3, 3 := sum_congr rfl fun a ha => (mem_filter.1 ha).2
          rw [hc, sum_const]; change R3.card * 3 = _; omega
        have hs2 : 6 - R3.card ≤ ∑ a ∈ Used \ R3, r F L a := by
          have hlow := card_nsmul_le_sum (Used \ R3) (fun a => r F L a) 1 fun a ha => (mem_filter.1 (mem_sdiff.1 ha).1).2
          change (Used \ R3).card * 1 ≤ _ at hlow; omega
        have hle6 : R3.card ≤ 6 := (card_le_card (filter_subset _ _)).trans_eq h6
        omega
      have h15 := s6_eq1_anc_card_le15 g h6 hx0S
      have hlow := card_nsmul_le_sum (Anc F L) (fun M => (M \ L).card.choose 2) 1 fun M hM => by
        have h2 := two_sdiff g (mem_union_left _ hM); have := Nat.choose_le_choose 2 h2; simpa using this
      change (Anc F L).card * 1 ≤ _ at hlow; omega
    have hy0_ex : ∃ y0 ∈ Y, (PiY.erase y0).card ≤ 3 := by
      by_cases hE : PiY = ∅
      · obtain ⟨y0, hy0⟩ := card_pos.1 (by omega : 0 < Y.card)
        exact ⟨y0, hy0, by rw [hE, erase_empty, card_empty]; omega⟩
      · obtain ⟨y0, hy0P⟩ := nonempty_iff_ne_empty.2 hE
        exact ⟨y0, (mem_filter.1 hy0P).1, by rw [card_erase_of_mem hy0P]; omega⟩
    obtain ⟨y0, hy0Y, hS3⟩ := hy0_ex
    obtain ⟨M0, hM0sub, hM0ny0, hM0pd, hM0cov⟩ := s6_eq1_exists_m0_for_y0 g hL h6 hx0S y0 hy0Y (PiY.erase y0)
      (erase_subset_erase y0 (filter_subset _ _)) hS3 (fun p hp => (mem_filter.1 (mem_of_mem_erase hp)).2.1)
    have hcopy_ex : ∃ (Ccp : Finset Line) (cpCol : Line → P), Ccp ⊆ Anc F L ∧
        (∀ M ∈ Ccp, cpCol M ∈ Y.erase y0 ∧ cpCol M ∉ M) ∧
        (∀ M ∈ Ccp, ∀ N ∈ Ccp, M ≠ N → cpCol M = cpCol N → Disjoint M N) ∧
        (∀ a ∈ R3, (Ccp ∩ thru (Anc F L) a).card = 2) ∧ (∀ b ∈ R2, (Ccp ∩ thru (Anc F L) b).card = 1) := by
      by_cases hle5 : R3.card + R2.card ≤ 5
      · obtain ⟨Ccp, cpCol, h1, h2, h3, h4, h5, _, _⟩ :=
          s6_eq1_copy_plan_le5 g hL h6 hx0S y0 hy0Y hle5 hR3_le4 none (fun _ h => by simp at h)
        exact ⟨Ccp, cpCol, h1, h2, h3, h4, h5⟩
      · have hsum6 : R3.card + R2.card = 6 := by omega
        by_cases hk0 : R3.card = 0
        · exact s6_eq1_copy_eq6_k0 g hL h6 hx0S y0 hy0Y hk0 (by dsimp only [R3, R2] at hk0 hsum6 ⊢; omega)
        by_cases hk1 : R3.card = 1
        · exact s6_eq1_copy_eq6_k1 g hL h6 hx0S y0 hy0Y hk1 (by dsimp only [R3, R2] at hk1 hsum6 ⊢; omega)
        · have hk3 : R3.card ≤ 3 := by
            by_contra hgt; have hk4 : R3.card = 4 := by omega
            have hsr := s6_eq1_sum_r_eq_anc g hL
            have hR32_eqL : R3 ∪ R2 = L := eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
              (by rw [card_union_of_disjoint hR32_disj, hsum6, h6])
            have h16 : (Anc F L).card = 16 := by
              have hsumU : ∑ a ∈ L, r F L a = ∑ a ∈ R3 ∪ R2, r F L a := by rw [hR32_eqL]
              rw [← hsr, hsumU, sum_union hR32_disj]
              have hc3 : ∑ a ∈ R3, r F L a = ∑ _a ∈ R3, 3 := sum_congr rfl fun a ha => (mem_filter.1 ha).2
              have hc2 : ∑ b ∈ R2, r F L b = ∑ _b ∈ R2, 2 := sum_congr rfl fun b hb => (mem_filter.1 hb).2
              rw [hc3, hc2, sum_const, sum_const]; change R3.card * 3 + R2.card * 2 = 16; omega
            have h15 := s6_eq1_anc_card_le15 g h6 hx0S
            have hlow := card_nsmul_le_sum (Anc F L) (fun M => (M \ L).card.choose 2) 1 fun M hM => by
              have h2 := two_sdiff g (mem_union_left _ hM); have := Nat.choose_le_choose 2 h2; simpa using this
            change (Anc F L).card * 1 ≤ _ at hlow; omega
          exact s6_eq1_copy_eq6_k23 g hL h6 hx0S y0 hy0Y ⟨by dsimp only [R3] at hk0 hk1 ⊢; omega, hk3⟩ hsum6
    obtain ⟨Ccp, cpCol, h1, h2, h3, h4, h5⟩ := hcopy_ex
    exact build_s6_eq1 g hL h6 hS6eq y0 hy0Y M0 hM0sub hM0ny0 hM0pd
      (fun y hy ho5 hex => by by_cases h : y = y0; exact Or.inl h; exact Or.inr (hM0cov y (mem_erase.2 ⟨h, mem_filter.2 ⟨hy, ho5, hex⟩⟩)))
      ∅ (empty_subset _) (fun _ h => absurd h (notMem_empty _)) Ccp cpCol h1 (disjoint_empty_right _) h2 h3 h4 h5
      (fun h => by omega) (fun h => by omega)
  -- Nu geldt 1 ≤ u F L ≤ 5 (dus Used.card ≤ 5 en R3.card + R2.card ≤ 5)!
  have hu_pos : 0 < u F L := by omega
  have hu_le5 : u F L ≤ 5 := by omega
  have hsum_le5 : R3.card + R2.card ≤ 5 := by omega
  -- 3. Als R3.card = 5: alle 15 paren in Anc, OutY = ∅, D6 = univ \ L, u = 1 ⇒ k6_onefact_colorable!
  by_cases hk5 : R3.card = 5
  · have hUsed5 : Used.card = 5 := by omega
    have hu1 : u F L = 1 := by omega
    have hAnc15 : (Anc F L).card = 15 := by
      have hsr := s6_eq1_sum_r_eq_anc g hL
      have hge : 15 ≤ (Anc F L).card := by
        have hle := sum_le_sum_of_subset (show R3 ⊆ L from filter_subset _ _) (f := fun a => r F L a)
        have hc : ∑ a ∈ R3, r F L a = ∑ _a ∈ R3, 3 := sum_congr rfl fun a ha => (mem_filter.1 ha).2
        rw [hc, sum_const, hk5] at hle; change 5 * 3 ≤ _ at hle; omega
      have h15 := s6_eq1_anc_card_le15 g h6 hx0S
      have hlow := card_nsmul_le_sum (Anc F L) (fun M => (M \ L).card.choose 2) 1 fun M hM => by
        have h2 := two_sdiff g (mem_union_left _ hM); have := Nat.choose_le_choose 2 h2; simpa using this
      change (Anc F L).card * 1 ≤ _ at hlow; omega
    have hAnc_all2 : ∀ M ∈ Anc F L, (M \ L).card = 2 := fun M hM => by
      have hge2 := two_sdiff g (mem_union_left _ hM); by_contra hne
      have h3 : 3 ≤ (M \ L).card.choose 2 := by have := Nat.choose_le_choose 2 (show 3 ≤ (M \ L).card by omega); simpa using this
      have hrest : 14 ≤ ∑ N ∈ (Anc F L).erase M, (N \ L).card.choose 2 := by
        have hs := card_nsmul_le_sum ((Anc F L).erase M) (fun N => (N \ L).card.choose 2) 1 fun N hN => by
          have h2 := two_sdiff g (mem_union_left _ (mem_of_mem_erase hN)); have := Nat.choose_le_choose 2 h2; simpa using this
        change ((Anc F L).erase M).card * 1 ≤ _ at hs; rw [card_erase_of_mem hM, hAnc15] at hs; omega
      have h15 := s6_eq1_anc_card_le15 g h6 hx0S; rw [← add_sum_erase _ _ hM] at h15; omega
    have hAncP_eq : (Anc F L).image (fun M => M \ L) = Y.powersetCard 2 := eq_of_subset_of_card_le
      (fun e he => by obtain ⟨M, hM, rfl⟩ := mem_image.1 he; exact mem_powersetCard.2 ⟨s6_eq1_anc_sub_Y g h6 hx0S hM, hAnc_all2 M hM⟩)
      (by rw [card_image_of_injOn, hAnc15, card_powersetCard, hY6]; decide
          intro M1 h1 M2 h2 hEq; obtain ⟨u, v, huv, h1e⟩ := card_eq_two.1 (hAnc_all2 M1 h1)
          have h2e : M2 \ L = {u, v} := hEq.symm.trans h1e
          exact g.eq (mem_filter.1 h1).1 (mem_filter.1 h2).1 huv
            (mem_sdiff.1 (h1e.symm ▸ mem_insert_self _ _)).1 (mem_sdiff.1 (h1e.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
            (mem_sdiff.1 (h2e.symm ▸ mem_insert_self _ _)).1 (mem_sdiff.1 (h2e.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1)
    have hOutY_empty : OutY = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro M hM
      obtain ⟨hMO, hsub⟩ := mem_filter.1 hM; have h2 := two_sdiff g (mem_union_right _ hMO)
      obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (by omega : 1 < (M \ L).card)
      have hp : ({u, v} : Finset P) ∈ (Anc F L).image (fun N => N \ L) := hAncP_eq.symm ▸ mem_powersetCard.2
        ⟨fun z hz => by rcases mem_insert.1 hz with rfl | hz; exact hsub hu; rw [mem_singleton.1 hz]; exact hsub hv, card_pair huv⟩
      obtain ⟨N, hNA, hNeq⟩ := mem_image.1 hp
      have hMN : M = N := g.eq (mem_filter.1 hMO).1 (mem_filter.1 hNA).1 huv
        (mem_sdiff.1 hu).1 (mem_sdiff.1 hv).1 (mem_sdiff.1 (hNeq.symm ▸ mem_insert_self _ _)).1 (mem_sdiff.1 (hNeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
      exact disjoint_left.1 anc_disjoint_out (hMN ▸ hNA) hMO
    have hD6all : D6 F L = univ \ L := eq_of_subset_of_card_le (filter_subset _ _) (by
      have hsub : univ \ L ⊆ D6 F L := fun x hx => by
        by_cases hxx : x = x0; · exact hxx ▸ s6_mem_d6 g h6 hx0S
        · have hxY : x ∈ Y := mem_erase.2 ⟨hxx, hx⟩
          have hA5 : 5 ≤ (thru (Anc F L) x).card := by
            have := countVia (Y.erase x) (thru (Anc F L) x) (fun z M => M \ L = {x, z})
              (fun z hz => by
                have hp : ({x, z} : Finset P) ∈ (Anc F L).image (fun N => N \ L) := hAncP_eq.symm ▸ mem_powersetCard.2
                  ⟨fun w hw => by rcases mem_insert.1 hw with rfl | hw; exact hxY; rw [mem_singleton.1 hw]; exact mem_of_mem_erase hz,
                   card_pair (ne_of_mem_erase hz).symm⟩
                obtain ⟨N, hNA, hNeq⟩ := mem_image.1 hp
                exact ⟨N, mem_thru.2 ⟨hNA, (mem_sdiff.1 (hNeq.symm ▸ mem_insert_self _ _)).1⟩, hNeq⟩)
              (fun z1 hz1 z2 hz2 M _ h1 h2 => by
                have : z1 ∈ ({x, z2} : Finset P) := h2 ▸ h1.symm ▸ mem_insert_of_mem (mem_singleton_self _)
                rcases mem_insert.1 this with h | h; exact absurd h (ne_of_mem_erase hz1); exact mem_singleton.1 h)
            rw [card_erase_of_mem hxY, hY6] at this; exact this
          have ho1 : 1 ≤ o F L x := card_pos.2 ⟨{x0, x}, mem_thru.2 ⟨s6_pair_out g hL h6 hx0S (mem_sdiff.1 hx).2 (Ne.symm hxx), mem_insert_of_mem (mem_singleton_self _)⟩⟩
          have hb := outside_budget g (mem_sdiff.1 hx).2; rw [card_outside_seven h6] at hb
          exact mem_filter.2 ⟨hx, by omega⟩
      exact card_le_card hsub)
    exact k6_onefact_colorable g hL h6 hS6eq hu1 hD6all (fun M1 h1 _ _ h1s _ => absurd (mem_filter.2 ⟨h1, h1s⟩) (hOutY_empty ▸ notMem_empty _))
  -- 4. Nu 1 ≤ u ≤ 5 en R3.card ≤ 4!
  have hR3_le4 : R3.card ≤ 4 := by omega
  let D6Y := (D6 F L).erase x0
  have hD6Y_sub : D6Y ⊆ Y := erase_subset_erase x0 (filter_subset _ _)
  have hD6_card : (D6 F L).card = D6Y.card + 1 := by
    have := card_erase_of_mem (s6_mem_d6 g h6 hx0S); change D6Y.card = (D6 F L).card - 1 at this
    have hpos := card_pos.2 ⟨x0, s6_mem_d6 g h6 hx0S⟩; omega
  -- Universele afmaker zodra (y0, M0) gegeven is met PiY gedekt en |remD6| ≤ 1!
  have finish_le1 : ∀ (y0 : P) (hy0Y : y0 ∈ Y) (M0 : Finset Line),
      M0 ⊆ OutY → (∀ M ∈ M0, y0 ∉ M) → (∀ A ∈ M0, ∀ B ∈ M0, A ≠ B → Disjoint A B) →
      (∀ y ∈ PiY, y = y0 ∨ ∃ M ∈ M0, y ∈ M) →
      (D6Y.filter (fun z => z ≠ y0 ∧ ∀ M ∈ M0, z ∉ M)).card ≤ 1 →
      EFL13Completion.Colorable F := by
    intro y0 hy0Y M0 hM0sub hM0ny0 hM0pd hM0pi hrem_le1
    obtain ⟨Ccp, cpCol, hCcpA, hcpC, hcpP, hcpR3, hcpR2, hdeg4, _⟩ :=
      s6_eq1_copy_plan_le5 g hL h6 hx0S y0 hy0Y hsum_le5 hR3_le4 none (fun _ h => by simp at h)
    let remD6 := D6Y.filter (fun z => z ≠ y0 ∧ ∀ M ∈ M0, z ∉ M)
    change remD6.card ≤ 1 at hrem_le1
    by_cases hrem0 : remD6.card = 0
    · refine build_s6_eq1 g hL h6 hS6eq y0 hy0Y M0 hM0sub hM0ny0 hM0pd
        (fun y hy ho5 hex => hM0pi y (mem_filter.2 ⟨hy, ho5, hex⟩))
        ∅ (empty_subset _) (fun _ h => absurd h (notMem_empty _)) Ccp cpCol hCcpA (disjoint_empty_right _) hcpC hcpP hcpR3 hcpR2 ?_ ?_
      · intro _ x hxD
        by_cases hxx : x = x0; · exact Or.inl hxx
        by_cases hxy : x = y0; · exact Or.inr (Or.inl hxy)
        · by_contra hno; push Not at hno
          have hpos : 0 < remD6.card := card_pos.2 ⟨x, mem_filter.2 ⟨mem_erase.2 ⟨hxx, hxD⟩, hxy, hno.2.2.1⟩⟩
          omega
      · intro _
        have hEq7 : (univ \ L).filter (fun x => (∀ N ∈ (∅ : Finset Line), x ∉ N) ∧
            (x ∈ D6 F L → x = x0 ∨ x = y0 ∨ ∃ M ∈ M0, x ∈ M)) = univ \ L := by
          ext x; simp only [mem_filter, notMem_empty, IsEmpty.forall_iff, implies_true, true_and, and_iff_left_iff_imp]
          intro _ hxD
          by_cases hxx : x = x0; · exact Or.inl hxx
          by_cases hxy : x = y0; · exact Or.inr (Or.inl hxy)
          · by_contra hno; push Not at hno
            have hpos : 0 < remD6.card := card_pos.2 ⟨x, mem_filter.2 ⟨mem_erase.2 ⟨hxx, hxD⟩, hxy, hno.2.2⟩⟩
            omega
        rw [hEq7, card_outside_seven h6]; omega
    · have hrem1 : remD6.card = 1 := by omega
      obtain ⟨z, hzEq⟩ := card_eq_one.1 hrem1
      have hzRem : z ∈ remD6 := hzEq ▸ mem_singleton_self z
      have hzD6Y := (mem_filter.1 hzRem).1
      have hzY : z ∈ Y := hD6Y_sub hzD6Y
      have hzy0 : z ≠ y0 := (mem_filter.1 hzRem).2.1
      have hznotM0 : ∀ M ∈ M0, z ∉ M := (mem_filter.1 hzRem).2.2
      have hthru5 : (thru HY z).card = 5 := by
        have h6z := (mem_filter.1 (mem_of_mem_erase hzD6Y)).2
        have hpair0 : ({x0, z} : Line) ∈ thru (Out F L) z :=
          mem_thru.2 ⟨s6_pair_out g hL h6 hx0S (mem_sdiff.1 (mem_of_mem_erase hzY)).2 (ne_of_mem_erase hzY).symm, mem_insert_of_mem (mem_singleton_self _)⟩
        have hEqU : thru HY z = thru (Anc F L) z ∪ (thru (Out F L) z).erase {x0, z} := by
          ext M; simp only [thru, HY, mem_union, mem_filter, mem_erase]; constructor
          · rintro ⟨⟨hMH, hMne, hsub⟩, hzM⟩
            rcases hp_cases hMH with rfl | hA | hO
            · exact absurd rfl hMne
            · exact Or.inl ⟨hA, hzM⟩
            · exact Or.inr ⟨fun h => ne_of_mem_erase (hsub (mem_sdiff.2 ⟨h ▸ mem_insert_self _ _, (mem_s6.1 hx0S).1⟩)) rfl, hO, hzM⟩
          · rintro (⟨hA, hzM⟩ | ⟨hne, hO, hzM⟩)
            · exact ⟨mem_filter.1 (s6_eq1_anc_in_HY g h6 hx0S hA), hzM⟩
            · have h2 := two_sdiff g (mem_union_right _ hO)
              refine ⟨⟨out_subset_hp g hO, fun h => by rw [h, sdiff_self] at h2; simp at h2, fun w hw =>
                mem_erase.2 ⟨fun hwx => hne (g.eq (mem_filter.1 hO).1 (mem_filter.1 (mem_thru.1 hpair0).1).1 (ne_of_mem_erase hzY).symm
                  (hwx ▸ (mem_sdiff.1 hw).1) hzM (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))),
                  mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hw).2⟩⟩⟩, hzM⟩
        have hdisjAO : Disjoint (thru (Anc F L) z) ((thru (Out F L) z).erase {x0, z}) :=
          disjoint_left.2 fun M h1 h2 => disjoint_left.1 anc_disjoint_out (mem_thru.1 h1).1 (mem_thru.1 (mem_of_mem_erase h2)).1
        have hpos : 0 < (thru (Out F L) z).card := card_pos.2 ⟨_, hpair0⟩
        rw [hEqU, card_union_of_disjoint hdisjAO, card_erase_of_mem hpair0]; unfold o at h6z; omega
      have hdegz4 := hdeg4 z (mem_erase.2 ⟨hzy0, hzY⟩)
      obtain ⟨ez, hezS⟩ := card_pos.1 (by
        have := card_sdiff_add_card_inter (thru HY z) (Ccp.filter (fun M => z ∈ M))
        have := card_le_card (inter_subset_right (s₁ := thru HY z) (s₂ := Ccp.filter (fun M => z ∈ M)))
        omega : 0 < (thru HY z \ Ccp.filter (fun M => z ∈ M)).card)
      obtain ⟨hezHYz, heznotC⟩ := mem_sdiff.1 hezS
      have hezHY := (mem_thru.1 hezHYz).1; have hzez := (mem_thru.1 hezHYz).2
      have hez_notCcp : ez ∉ Ccp := fun h => heznotC (mem_filter.2 ⟨h, hzez⟩)
      have hez_notM0 : ez ∉ M0 := fun h => hznotM0 ez h hzez
      have hez_c2 : (ez \ L).card = 2 := d6_all_pairs g h6 (mem_of_mem_erase hzD6Y) (mem_filter.1 hezHY).1 (mem_filter.1 hezHY).2.1 hzez
      refine build_s6_eq1 g hL h6 hS6eq y0 hy0Y M0 hM0sub hM0ny0 hM0pd
        (fun y hy ho5 hex => hM0pi y (mem_filter.2 ⟨hy, ho5, hex⟩))
        {ez} (singleton_subset_iff.2 (mem_sdiff.2 ⟨hezHY, hez_notM0⟩))
        (fun A hA B hB hne => absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne)
        Ccp cpCol hCcpA (disjoint_singleton_right.2 hez_notCcp) hcpC hcpP hcpR3 hcpR2 ?_ ?_
      · intro _ x hxD
        by_cases hxx : x = x0; · exact Or.inl hxx
        by_cases hxy : x = y0; · exact Or.inr (Or.inl hxy)
        by_cases hM0x : ∃ M ∈ M0, x ∈ M; · exact Or.inr (Or.inr (Or.inl hM0x))
        · push Not at hM0x
          have hxz : x = z := mem_singleton.1 (hzEq ▸ mem_filter.2 ⟨mem_erase.2 ⟨hxx, hxD⟩, hxy, hM0x⟩)
          exact Or.inr (Or.inr (Or.inr ⟨ez, mem_singleton_self _, hxz ▸ hzez⟩))
      · intro _
        have hsubG : (univ \ L) \ (ez \ L) ⊆ (univ \ L).filter (fun x =>
            (∀ N ∈ ({ez} : Finset Line), x ∉ N) ∧ (x ∈ D6 F L → x = x0 ∨ x = y0 ∨ ∃ M ∈ M0, x ∈ M)) := by
          intro x hx; obtain ⟨hxX, hxnot⟩ := mem_sdiff.1 hx
          refine mem_filter.2 ⟨hxX, fun N hN hxN => hxnot (mem_sdiff.2 ⟨(mem_singleton.1 hN) ▸ hxN, (mem_sdiff.1 hxX).2⟩), fun hxD => ?_⟩
          by_cases hxx : x = x0; · exact Or.inl hxx
          by_cases hxy : x = y0; · exact Or.inr (Or.inl hxy)
          by_contra hno; push Not at hno
          have hxz : x = z := mem_singleton.1 (hzEq ▸ mem_filter.2 ⟨mem_erase.2 ⟨hxx, hxD⟩, hxy, hno.2.2⟩)
          exact hxnot (mem_sdiff.2 ⟨hxz ▸ hzez, (mem_sdiff.1 hxX).2⟩)
        have h5 : ((univ \ L) \ (ez \ L)).card = 5 := by
          rw [card_sdiff_of_subset (fun x hx => mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hx).2⟩), card_outside_seven h6, hez_c2]
        exact hu_le5.trans (h5 ▸ card_le_card hsubG)
  -- Gevalsplitsing op D6Y.card ∈ {0, 1, 2, 3, 6}!
  have hD6Y_cases : D6Y.card ≤ 1 ∨ D6Y.card = 2 ∨ D6Y.card = 3 ∨ D6Y.card = 6 := by
    have hle6 : D6Y.card ≤ 6 := (card_le_card hD6Y_sub).trans_eq hY6
    have hne56 := d6_card_ne_five_six g h6
    omega
  rcases hD6Y_cases with hD01 | hD2 | hD3 | hD6
  · -- Geval |D6Y| ≤ 1:
    have hy0_ex : ∃ y0 ∈ Y, (PiY.erase y0).card ≤ 3 := by
      by_cases hE : PiY = ∅
      · obtain ⟨y0, hy0⟩ := card_pos.1 (by omega : 0 < Y.card)
        exact ⟨y0, hy0, by rw [hE, erase_empty, card_empty]; omega⟩
      · obtain ⟨y0, hy0P⟩ := nonempty_iff_ne_empty.2 hE
        exact ⟨y0, (mem_filter.1 hy0P).1, by rw [card_erase_of_mem hy0P]; omega⟩
    obtain ⟨y0, hy0Y, hS3⟩ := hy0_ex
    obtain ⟨M0, hM0sub, hM0ny0, hM0pd, hM0cov⟩ := s6_eq1_exists_m0_for_y0 g hL h6 hx0S y0 hy0Y (PiY.erase y0)
      (erase_subset_erase y0 (filter_subset _ _)) hS3 (fun p hp => (mem_filter.1 (mem_of_mem_erase hp)).2.1)
    exact finish_le1 y0 hy0Y M0 hM0sub hM0ny0 hM0pd
      (fun y hy => by by_cases h : y = y0; exact Or.inl h; exact Or.inr (hM0cov y (mem_erase.2 ⟨h, hy⟩)))
      ((card_le_card (filter_subset _ _)).trans hD01)
  · -- Geval |D6Y| = 2 (|D6| = 3 ⇒ 4-lijn Q op Y \ D6Y ⇒ PiY ⊆ D6Y)!
    obtain ⟨d1, d2, hd12, hD2eq⟩ := card_eq_two.1 hD2
    have hd1Y : d1 ∈ Y := hD6Y_sub (hD2eq ▸ mem_insert_self _ _)
    have hd2Y : d2 ∈ Y := hD6Y_sub (hD2eq ▸ mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨Q, hQHp, hQne, hQeq⟩ := d6_card_three_is_quad g h6 (by omega)
    have hPiY_sub_D6Y : PiY ⊆ D6Y := fun y hy => by
      by_contra hnotD
      have hyY := (mem_filter.1 hy).1; have ho5 := (mem_filter.1 hy).2.1
      have hyQ : y ∈ Q \ L := hQeq.symm ▸ mem_sdiff.2 ⟨mem_of_mem_erase hyY, fun h => hnotD (mem_erase.2 ⟨ne_of_mem_erase hyY, h⟩)⟩
      have hQ4 : (Q \ L).card = 4 := by rw [hQeq, card_sdiff_of_subset (show D6 F L ⊆ univ \ L from filter_subset _ _), card_outside_seven h6]; omega
      obtain ⟨_, _, hle3, _, hAp⟩ := s6_eq1_o5_props g hL h6 hx0S hyY ho5
      rcases hp_cases hQHp with rfl | hA | hO
      · exact hQne rfl
      · have h2 := (hAp Q (mem_thru.2 ⟨hA, (mem_sdiff.1 hyQ).1⟩)).1; omega
      · have h3 := hle3 Q (mem_thru.2 ⟨mem_filter.2 ⟨hO, fun z hz => mem_erase.2
            ⟨fun h => (mem_sdiff.1 (hQeq ▸ hz)).2 (h ▸ s6_mem_d6 g h6 hx0S), (mem_sdiff.1 (hQeq ▸ hz)).1⟩⟩, (mem_sdiff.1 hyQ).1⟩)
        omega
    by_cases hd2P : d2 ∈ PiY
    · obtain ⟨hO4, _, _, _, _⟩ := s6_eq1_o5_props g hL h6 hx0S hd2Y (mem_filter.1 hd2P).2.1
      change (thru OutY d2).card = 4 at hO4
      -- Minstens 3 lijnen in thru OutY d2 mijden d1!
      have hhit1 : ((thru OutY d2).filter (fun M => d1 ∈ M)).card ≤ 1 := by
        apply card_le_one.2; intro M1 h1 M2 h2
        exact g.eq (mem_filter.1 (mem_filter.1 (mem_thru.1 (mem_filter.1 h1).1).1).1).1
          (mem_filter.1 (mem_filter.1 (mem_thru.1 (mem_filter.1 h2).1).1).1).1 hd12
          (mem_filter.1 h1).2 (mem_thru.1 (mem_filter.1 h1).1).2 (mem_filter.1 h2).2 (mem_thru.1 (mem_filter.1 h2).1).2
      obtain ⟨E, hES⟩ := card_pos.1 (by
        have := card_sdiff_add_card_inter (thru OutY d2) ((thru OutY d2).filter (fun M => d1 ∈ M))
        have := card_le_card (inter_subset_right (s₁ := thru OutY d2) (s₂ := (thru OutY d2).filter (fun M => d1 ∈ M)))
        omega : 0 < (thru OutY d2 \ (thru OutY d2).filter (fun M => d1 ∈ M)).card)
      obtain ⟨hEd2, hEnot1⟩ := mem_sdiff.1 hES
      have hd1notE : d1 ∉ E := fun h => hEnot1 (mem_filter.2 ⟨hEd2, h⟩)
      exact finish_le1 d1 hd1Y {E} (singleton_subset_iff.2 (mem_thru.1 hEd2).1)
        (fun M hM => (mem_singleton.1 hM) ▸ hd1notE)
        (fun A hA B hB hne => absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne)
        (fun y hy => by rcases mem_insert.1 (hD2eq ▸ hPiY_sub_D6Y hy) with rfl | h
                        · exact Or.inl rfl
                        · exact Or.inr ⟨E, mem_singleton_self _, (mem_singleton.1 h) ▸ (mem_thru.1 hEd2).2⟩)
        (by have hE0 : D6Y.filter (fun z => z ≠ d1 ∧ ∀ M ∈ ({E} : Finset Line), z ∉ M) = ∅ := by
              rw [eq_empty_iff_forall_notMem]; intro z hz
              rcases mem_insert.1 (hD2eq ▸ (mem_filter.1 hz).1) with h | h
              · exact (mem_filter.1 hz).2.1 h
              · exact (mem_filter.1 hz).2.2 E (mem_singleton_self _) ((mem_singleton.1 h) ▸ (mem_thru.1 hEd2).2)
            rw [hE0, card_empty]; omega)
    · exact finish_le1 d1 hd1Y ∅ (empty_subset _) (fun _ h => absurd h (notMem_empty _))
        (fun _ h => absurd h (notMem_empty _))
        (fun y hy => by rcases mem_insert.1 (hD2eq ▸ hPiY_sub_D6Y hy) with rfl | h
                        · exact Or.inl rfl
                        · exact absurd ((mem_singleton.1 h) ▸ hy) hd2P)
        (by have hsub : D6Y.filter (fun z => z ≠ d1 ∧ ∀ M ∈ (∅ : Finset Line), z ∉ M) ⊆ {d2} := fun z hz => by
              rcases mem_insert.1 (hD2eq ▸ (mem_filter.1 hz).1) with h | h
              · exact absurd h (mem_filter.1 hz).2.1
              · exact h
            exact (card_le_card hsub).trans (by rw [card_singleton]))
  · -- Geval |D6Y| = 3 (|D6| = 4 ⇒ unieke 3-lijn T op Y \ D6Y)!
    obtain ⟨T, hTHp, hTne, hTeq⟩ := d6_card_four_is_triple g h6 (by omega)
    let Tpts := Y \ D6Y
    have hTpts_eq : T \ L = Tpts := by
      rw [hTeq]; ext z; simp only [Tpts, D6Y, Y, mem_sdiff, mem_erase, mem_univ, true_and]; constructor
      · rintro ⟨hzL, hzD⟩; exact ⟨⟨fun h => hzD (h ▸ s6_mem_d6 g h6 hx0S), hzL⟩, fun h => hzD h.2⟩
      · rintro ⟨⟨hzx, hzL⟩, hnot⟩; exact ⟨hzL, fun h => hnot ⟨hzx, h⟩⟩
    have hTpts3 : Tpts.card = 3 := by rw [card_sdiff_of_subset hD6Y_sub, hY6, hD3]
    obtain ⟨d1, hd1D, d2, hd2D, hd12⟩ := one_lt_card.1 (by omega : 1 < D6Y.card)
    have hd3c : ((D6Y.erase d1).erase d2).card = 1 := by rw [card_erase_of_mem (mem_erase.2 ⟨hd12.symm, hd2D⟩), card_erase_of_mem hd1D, hD3]
    obtain ⟨d3, hd3Eq⟩ := card_eq_one.1 hd3c
    have hd3D : d3 ∈ D6Y := mem_of_mem_erase (mem_of_mem_erase (hd3Eq ▸ mem_singleton_self d3))
    have hd13 : d1 ≠ d3 := (ne_of_mem_erase (mem_of_mem_erase (hd3Eq ▸ mem_singleton_self d3))).symm
    have hd23 : d2 ≠ d3 := (ne_of_mem_erase (hd3Eq ▸ mem_singleton_self d3)).symm
    have hD3eq : D6Y = {d1, d2, d3} := by rw [← insert_erase hd1D, ← insert_erase (mem_erase.2 ⟨hd12.symm, hd2D⟩), hd3Eq]
    have hpair_HY_D : ∀ d ∈ D6Y, ∀ y ∈ Y, d ≠ y → ∃ M ∈ HY, M \ L = {d, y} := fun d hd y hy hdy => by
      obtain ⟨M, hMH, hMne, hMeq⟩ := d6_pair_line g h6 (mem_of_mem_erase hd) (mem_sdiff.1 (mem_of_mem_erase hy)).2 hdy
      refine ⟨M, mem_filter.2 ⟨hMH, hMne, by rw [hMeq]; intro z hz; rcases mem_insert.1 hz with rfl | hz; exact hD6Y_sub hd; rw [mem_singleton.1 hz]; exact hy⟩, hMeq⟩
    by_cases hOut_only_T : ∀ E ∈ OutY, E = T
    · -- Subgeval OutY ⊆ {T}: alle 12 randen buiten T zijn in Anc, elk R3 matcht T naar D6Y, 3 D6Y-randen in 3 verschillende ankers ⇒ u=1, k=2, r2=3, PiY=∅!
      have hpair_Anc : ∀ d ∈ D6Y, ∀ y ∈ Y, d ≠ y → ∃ M ∈ Anc F L, M \ L = {d, y} := fun d hd y hy hdy => by
        obtain ⟨M, hMHY, hMeq⟩ := hpair_HY_D d hd y hy hdy
        rcases hp_cases (mem_filter.1 hMHY).1 with h | hA | hO
        · exact absurd h (mem_filter.1 hMHY).2.1
        · exact ⟨M, hA, hMeq⟩
        · exfalso
          have hMT : M = T := hOut_only_T M (mem_filter.2 ⟨hO, (mem_filter.1 hMHY).2.2⟩)
          have hdT : d ∈ Tpts := hTpts_eq ▸ hMT ▸ hMeq.symm ▸ mem_insert_self _ _
          exact (mem_sdiff.1 hdT).2 hd
      have hR3_cross : ∀ a ∈ R3, ∀ M ∈ thru (Anc F L) a, (M \ L ∩ D6Y).card = 1 ∧ (M \ L ∩ Tpts).card = 1 := fun a ha M hMa => by
        obtain ⟨hEqY, h2, hpd⟩ := s6_eq1_r3_partition g h6 hx0S (mem_filter.1 ha).1 (mem_filter.1 ha).2
        have hno_TT : ∀ N ∈ thru (Anc F L) a, ¬ (N \ L ⊆ Tpts) := fun N hNa hsubT => by
          obtain ⟨u, v, huv, hNeq⟩ := card_eq_two.1 (h2 N hNa)
          have huT : u ∈ T \ L := hTpts_eq.symm ▸ hsubT (hNeq.symm ▸ mem_insert_self _ _)
          have hvT : v ∈ T \ L := hTpts_eq.symm ▸ hsubT (hNeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
          have hNT : N = T := g.eq (mem_filter.1 (mem_thru.1 hNa).1).1 (mem_filter.1 hTHp).1 huv
            (mem_sdiff.1 (hNeq.symm ▸ mem_insert_self _ _)).1 (mem_sdiff.1 (hNeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
            (mem_sdiff.1 huT).1 (mem_sdiff.1 hvT).1
          have hN3 : (N \ L).card = 3 := by rw [hNT, hTpts_eq, hTpts3]
          have := h2 N hNa; omega
        have hT_le1 : ∀ N ∈ thru (Anc F L) a, (N \ L ∩ Tpts).card ≤ 1 := fun N hNa => by
          by_contra hgt; have hge2 : 2 ≤ (N \ L ∩ Tpts).card := by omega
          have hEqN : N \ L ∩ Tpts = N \ L := eq_of_subset_of_card_le inter_subset_left (by rw [h2 N hNa]; omega)
          exact hno_TT N hNa (hEqN ▸ inter_subset_right)
        have hsum3 : ∑ N ∈ thru (Anc F L) a, (N \ L ∩ Tpts).card = 3 := by
          have hEqT : (thru (Anc F L) a).biUnion (fun N => N \ L ∩ Tpts) = Tpts := by
            ext z; simp only [mem_biUnion, mem_inter]; constructor
            · rintro ⟨_, _, _, hzT⟩; exact hzT
            · intro hzT
              have hzY : z ∈ (univ \ L).erase x0 := (mem_sdiff.1 hzT).1
              obtain ⟨N, hNa, hzN⟩ := mem_biUnion.1 (hEqY.symm ▸ hzY)
              exact ⟨N, hNa, hzN, hzT⟩
          have hbi : ((thru (Anc F L) a).biUnion (fun N => N \ L ∩ Tpts)).card =
              ∑ N ∈ thru (Anc F L) a, (N \ L ∩ Tpts).card :=
            card_biUnion (fun N1 h1 N2 h2 hne => (hpd h1 h2 hne).mono inter_subset_left inter_subset_left)
          rw [hEqT, hTpts3] at hbi; exact hbi.symm
        have hT1 : (M \ L ∩ Tpts).card = 1 := by
          by_contra hne; have h0 : (M \ L ∩ Tpts).card = 0 := by have := hT_le1 M hMa; omega
          have hle2 : ∑ N ∈ thru (Anc F L) a, (N \ L ∩ Tpts).card ≤ 2 := by
            rw [← add_sum_erase _ _ hMa, h0, zero_add]
            have hs := sum_le_sum (s := (thru (Anc F L) a).erase M) fun N hN => hT_le1 N (mem_of_mem_erase hN)
            rw [sum_const, card_erase_of_mem hMa] at hs; have := (mem_filter.1 ha).2; unfold r at this; change _ ≤ ((thru (Anc F L) a).card - 1) * 1 at hs; omega
          omega
        have hpart : (M \ L ∩ D6Y).card + (M \ L ∩ Tpts).card = (M \ L).card := by
          rw [← card_union_of_disjoint (disjoint_left.2 fun z h1 h2 => (mem_sdiff.1 (mem_inter.1 h2).2).2 (mem_inter.1 h1).2)]
          congr 1; ext z; simp only [mem_union, mem_inter, mem_sdiff]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
          · intro h; by_cases hd : z ∈ D6Y; exact Or.inl ⟨h, hd⟩; exact Or.inr ⟨h, s6_eq1_anc_sub_Y g h6 hx0S (mem_thru.1 hMa).1 (mem_sdiff.2 h), hd⟩
        have := h2 M hMa; omega
      -- De 3 randen van D6Y liggen in 3 verschillende ankers buiten R3!
      obtain ⟨E12, hE12A, hE12eq⟩ := hpair_Anc d1 hd1D d2 (hD6Y_sub hd2D) hd12
      obtain ⟨E13, hE13A, hE13eq⟩ := hpair_Anc d1 hd1D d3 (hD6Y_sub hd3D) hd13
      obtain ⟨E23, hE23A, hE23eq⟩ := hpair_Anc d2 hd2D d3 (hD6Y_sub hd3D) hd23
      have hAnc_uniq : ∀ M ∈ Anc F L, ∀ a b : P, a ∈ L → b ∈ L → a ∈ M → b ∈ M → a = b := fun M hMA a b haL hbL haM hbM => by
        by_contra hne; exact (mem_filter.1 hMA).2.1 (g.eq (mem_filter.1 hMA).1 hL hne haM hbM haL hbL)
      have hAnc_get : ∀ M ∈ Anc F L, ∃ a ∈ Used, M ∈ thru (Anc F L) a := fun M hMA => by
        obtain ⟨a, haM, haL⟩ := not_disjoint_iff.1 (mem_filter.1 hMA).2.2.1
        exact ⟨a, mem_filter.2 ⟨haL, card_pos.2 ⟨M, mem_thru.2 ⟨hMA, haM⟩⟩⟩, mem_thru.2 ⟨hMA, haM⟩⟩
      obtain ⟨b12, hb12U, hE12b⟩ := hAnc_get E12 hE12A
      obtain ⟨b13, hb13U, hE13b⟩ := hAnc_get E13 hE13A
      obtain ⟨b23, hb23U, hE23b⟩ := hAnc_get E23 hE23A
      have hnotR3_D : ∀ (M : Line) (a : P), a ∈ Used → M ∈ thru (Anc F L) a → M \ L ⊆ D6Y → a ∉ R3 := fun M a _ hMa hsub haR3 => by
        have h1 := (hR3_cross a haR3 M hMa).1
        have hEq : M \ L ∩ D6Y = M \ L := inter_eq_left.2 hsub
        rw [hEq] at h1
        have h2 := two_sdiff g (mem_union_left _ (mem_thru.1 hMa).1); omega
      have hb12_notR3 : b12 ∉ R3 := hnotR3_D E12 b12 hb12U hE12b (by rw [hE12eq]; intro z hz; rcases mem_insert.1 hz with rfl | hz; exact hd1D; rw [mem_singleton.1 hz]; exact hd2D)
      have hb13_notR3 : b13 ∉ R3 := hnotR3_D E13 b13 hb13U hE13b (by rw [hE13eq]; intro z hz; rcases mem_insert.1 hz with rfl | hz; exact hd1D; rw [mem_singleton.1 hz]; exact hd3D)
      have hb23_notR3 : b23 ∉ R3 := hnotR3_D E23 b23 hb23U hE23b (by rw [hE23eq]; intro z hz; rcases mem_insert.1 hz with rfl | hz; exact hd2D; rw [mem_singleton.1 hz]; exact hd3D)
      have hb12_ne13 : b12 ≠ b13 := fun h => by
        have hEq := g.eq (mem_filter.1 hE12A).1 (mem_filter.1 hE13A).1 (fun (h' : d1 = b12) => (mem_sdiff.1 (mem_of_mem_erase (hD6Y_sub hd1D))).2 (by rw [h']; exact (mem_filter.1 hb12U).1))
          (mem_sdiff.1 (hE12eq.symm ▸ mem_insert_self _ _)).1 (mem_thru.1 hE12b).2
          (mem_sdiff.1 (hE13eq.symm ▸ mem_insert_self _ _)).1 (h ▸ (mem_thru.1 hE13b).2)
        have hd2in : d2 ∈ ({d1, d3} : Finset P) := hE13eq ▸ hEq ▸ hE12eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.1 hd2in with h' | h'; exact hd12 h'.symm; exact hd23 (mem_singleton.1 h')
      have hb12_ne23 : b12 ≠ b23 := fun h => by
        have hEq := g.eq (mem_filter.1 hE12A).1 (mem_filter.1 hE23A).1 (fun (h' : d2 = b12) => (mem_sdiff.1 (mem_of_mem_erase (hD6Y_sub hd2D))).2 (by rw [h']; exact (mem_filter.1 hb12U).1))
          (mem_sdiff.1 (hE12eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1 (mem_thru.1 hE12b).2
          (mem_sdiff.1 (hE23eq.symm ▸ mem_insert_self _ _)).1 (h ▸ (mem_thru.1 hE23b).2)
        have hd1in : d1 ∈ ({d2, d3} : Finset P) := hE23eq ▸ hEq ▸ hE12eq.symm ▸ mem_insert_self _ _
        rcases mem_insert.1 hd1in with h' | h'; exact hd12 h'; exact hd13 (mem_singleton.1 h')
      have hb13_ne23 : b13 ≠ b23 := fun h => by
        have hEq := g.eq (mem_filter.1 hE13A).1 (mem_filter.1 hE23A).1 (fun (h' : d3 = b13) => (mem_sdiff.1 (mem_of_mem_erase (hD6Y_sub hd3D))).2 (by rw [h']; exact (mem_filter.1 hb13U).1))
          (mem_sdiff.1 (hE13eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1 (mem_thru.1 hE13b).2
          (mem_sdiff.1 (hE23eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1 (h ▸ (mem_thru.1 hE23b).2)
        have hd1in : d1 ∈ ({d2, d3} : Finset P) := hE23eq ▸ hEq ▸ hE13eq.symm ▸ mem_insert_self _ _
        rcases mem_insert.1 hd1in with h' | h'; exact hd12 h'; exact hd13 (mem_singleton.1 h')
      have hUnotR3_ge3 : 3 ≤ (Used \ R3).card := by
        have hc3 : ({b12, b13, b23} : Finset P).card = 3 := by rw [card_insert_of_notMem (by simp [hb12_ne13, hb12_ne23]), card_pair hb13_ne23]
        rw [← hc3]; apply card_le_card; intro b hb
        rcases mem_insert.1 hb with rfl | hb; exact mem_sdiff.2 ⟨hb12U, hb12_notR3⟩
        rcases mem_insert.1 hb with rfl | hb; exact mem_sdiff.2 ⟨hb13U, hb13_notR3⟩
        rw [mem_singleton.1 hb]; exact mem_sdiff.2 ⟨hb23U, hb23_notR3⟩
      -- 12 randen buiten T in Anc ⇒ |Anc| ≥ 12!
      have hAnc_ge12 : 12 ≤ (Anc F L).card := by
        have h12 : (Y.powersetCard 2 \ Tpts.powersetCard 2).card = 12 := by
          rw [card_sdiff_of_subset (powersetCard_mono sdiff_subset), card_powersetCard, hY6, card_powersetCard, hTpts3]; decide
        rw [← h12]; refine countVia (Y.powersetCard 2 \ Tpts.powersetCard 2) (Anc F L) (fun e M => M \ L = e) ?_ ?_
        · intro e he; obtain ⟨hY2, hnotT⟩ := mem_sdiff.1 he
          obtain ⟨hsub, hc2⟩ := mem_powersetCard.1 hY2; obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hc2
          have huY := hsub (mem_insert_self _ _); have hvY := hsub (mem_insert_of_mem (mem_singleton_self _))
          by_cases huD : u ∈ D6Y
          · obtain ⟨M, hMA, hMeq⟩ := hpair_Anc u huD v hvY huv; exact ⟨M, hMA, hMeq⟩
          · have hvD : v ∈ D6Y := by
              by_contra hnotv; exact hnotT (mem_powersetCard.2 ⟨fun z hz => by
                rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨huY, huD⟩
                rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hvY, hnotv⟩, card_pair huv⟩)
            obtain ⟨M, hMA, hMeq⟩ := hpair_Anc v hvD u huY huv.symm; exact ⟨M, hMA, by rw [hMeq, pair_comm]⟩
        · intro e1 _ e2 _ M _ h1 h2; exact h1.symm.trans h2
      -- Tel som van r(a) over Used: 12 ≤ 3*R3 + 2*R2 + 1*(Used - R3 - R2), Used ≤ 5, Used - R3 ≥ 3 ⇒ u = 1, R3 = 2, R2 = 3!
      have hcounts : u F L = 1 ∧ R3.card = 2 ∧ R2.card = 3 := by
        have hsr := s6_eq1_sum_r_eq_anc g hL
        have hEqU : ∑ a ∈ L, r F L a = ∑ a ∈ Used, r F L a := by
          symm; refine sum_subset (filter_subset _ _) fun a haL haU => ?_
          by_contra hne; exact haU (mem_filter.2 ⟨haL, by omega⟩)
        have hR3_sub_U : R3 ⊆ Used := fun a ha => mem_filter.2 ⟨(mem_filter.1 ha).1, by have := (mem_filter.1 ha).2; omega⟩
        have hsp : ∑ a ∈ Used, r F L a = ∑ a ∈ R3, r F L a + ∑ a ∈ R2, r F L a + ∑ a ∈ Used \ (R3 ∪ R2), r F L a := by
          rw [← sum_union hR32_disj, ← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hR32_sub_U]
        have hs3 : ∑ a ∈ R3, r F L a = 3 * R3.card := by
          have hc : ∑ a ∈ R3, r F L a = ∑ _a ∈ R3, 3 := sum_congr rfl fun a ha => (mem_filter.1 ha).2
          rw [hc, sum_const]; change R3.card * 3 = _; omega
        have hs2 : ∑ a ∈ R2, r F L a = 2 * R2.card := by
          have hc : ∑ a ∈ R2, r F L a = ∑ _a ∈ R2, 2 := sum_congr rfl fun a ha => (mem_filter.1 ha).2
          rw [hc, sum_const]; change R2.card * 2 = _; omega
        have hs1 : ∑ a ∈ Used \ (R3 ∪ R2), r F L a ≤ (Used \ (R3 ∪ R2)).card := by
          have hle1 : ∀ a ∈ Used \ (R3 ∪ R2), r F L a ≤ 1 := fun a ha => by
            have haL := (mem_filter.1 (mem_sdiff.1 ha).1).1
            have hr3 := s6_eq1_r_le3 g h6 hS6eq haL
            have hne3 : r F L a ≠ 3 := fun h => (mem_sdiff.1 ha).2 (mem_union_left _ (mem_filter.2 ⟨haL, h⟩))
            have hne2 : r F L a ≠ 2 := fun h => (mem_sdiff.1 ha).2 (mem_union_right _ (mem_filter.2 ⟨haL, h⟩))
            omega
          have hs := sum_le_sum hle1; rw [sum_const] at hs; simpa using hs
        have hc_diff1 : (Used \ R3).card = Used.card - R3.card := card_sdiff_of_subset hR3_sub_U
        have hc_diff2 : (Used \ (R3 ∪ R2)).card = Used.card - (R3.card + R2.card) := by
          rw [card_sdiff_of_subset hR32_sub_U, card_union_of_disjoint hR32_disj]
        omega
      -- Alle punten y ∈ Y hebben o(y) ≤ 2 < 5, dus PiY = ∅!
      have hno_o5 : ∀ y ∈ Y, o F L y ≠ 5 := fun y hy ho5 => by
        obtain ⟨hO4, _, _, _, _⟩ := s6_eq1_o5_props g hL h6 hx0S hy ho5
        change (thru OutY y).card = 4 at hO4
        have hle1 : (thru OutY y).card ≤ 1 := by
          apply card_le_one.2; intro E1 h1 E2 h2
          exact (hOut_only_T E1 (mem_thru.1 h1).1).trans (hOut_only_T E2 (mem_thru.1 h2).1).symm
        omega
      -- Kies y0 = d1, M0 = ∅, Cg = {E23}, avoidM = some E23!
      have hd1_notE23 : d1 ∉ E23 := fun h => by
        have : d1 ∈ ({d2, d3} : Finset P) := hE23eq ▸ mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase (hD6Y_sub hd1D))).2⟩
        rcases mem_insert.1 this with h' | h'; exact hd12 h'; exact hd13 (mem_singleton.1 h')
      obtain ⟨Ccp, cpCol, hCcpA, hcpC, hcpP, hcpR3, hcpR2, _, hE23notCcp⟩ :=
        s6_eq1_copy_plan_le5 g hL h6 hx0S d1 (hD6Y_sub hd1D) hsum_le5 hR3_le4 (some E23) (fun M_av hEq => by
          have hMe : M_av = E23 := Option.some.inj hEq.symm; rw [hMe]
          refine ⟨hE23A, hd1_notE23, hcounts.2.1, hcounts.2.2,
            fun a ha hE23a => hb23_notR3 ((hAnc_uniq E23 hE23A b23 a (mem_filter.1 hb23U).1 (mem_filter.1 ha).1 (mem_thru.1 hE23b).2 (mem_thru.1 hE23a).2) ▸ ha),
            fun a ha M hMa hd1M => ?_⟩
          rw [hE23eq, disjoint_left]; intro z hzM hz23
          have hD1 := (hR3_cross a ha M hMa).1
          have hd1in : d1 ∈ M \ L ∩ D6Y := mem_inter.2 ⟨mem_sdiff.2 ⟨hd1M, (mem_sdiff.1 (mem_of_mem_erase (hD6Y_sub hd1D))).2⟩, hd1D⟩
          have hzD : z ∈ D6Y := by rcases mem_insert.1 hz23 with rfl | h; exact hd2D; rw [mem_singleton.1 h]; exact hd3D
          have hzd1 : z = d1 := card_le_one.1 (le_of_eq hD1) z (mem_inter.2 ⟨hzM, hzD⟩) d1 hd1in
          rcases mem_insert.1 (hzd1 ▸ hz23) with h' | h'; exact hd12 h'; exact hd13 (mem_singleton.1 h'))
      refine build_s6_eq1 g hL h6 hS6eq d1 (hD6Y_sub hd1D) ∅ (empty_subset _) (fun _ h => absurd h (notMem_empty _))
        (fun _ h => absurd h (notMem_empty _)) (fun y hy ho5 _ => absurd ho5 (hno_o5 y hy))
        {E23} (singleton_subset_iff.2 (mem_sdiff.2 ⟨s6_eq1_anc_in_HY g h6 hx0S hE23A, notMem_empty _⟩))
        (fun A hA B hB hne => absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne)
        Ccp cpCol hCcpA (disjoint_singleton_right.2 (hE23notCcp E23 rfl)) hcpC hcpP hcpR3 hcpR2 ?_ ?_
      · intro _ x hxD
        by_cases hxx : x = x0; · exact Or.inl hxx
        have hxD' : x ∈ D6Y := mem_erase.2 ⟨hxx, hxD⟩
        rcases mem_insert.1 (hD3eq ▸ hxD') with h1 | h1
        · exact Or.inr (Or.inl h1)
        rcases mem_insert.1 h1 with h2 | h3
        · exact Or.inr (Or.inr (Or.inr ⟨E23, mem_singleton_self _, h2.symm ▸ (mem_sdiff.1 (hE23eq.symm ▸ mem_insert_self _ _)).1⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨E23, mem_singleton_self _, (mem_singleton.1 h3).symm ▸ (mem_sdiff.1 (hE23eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩))
      · intro _
        have hx0_in : x0 ∈ (univ \ L).filter (fun x => (∀ N ∈ ({E23} : Finset Line), x ∉ N) ∧
            (x ∈ D6 F L → x = x0 ∨ x = d1 ∨ ∃ M ∈ (∅ : Finset Line), x ∈ M)) :=
          mem_filter.2 ⟨hx0X, fun N hN hxN => s6_not_mem_anc g h6 hx0S hE23A ((mem_singleton.1 hN) ▸ hxN), fun _ => Or.inl rfl⟩
        have hpos : 1 ≤ ((univ \ L).filter (fun x => (∀ N ∈ ({E23} : Finset Line), x ∉ N) ∧
            (x ∈ D6 F L → x = x0 ∨ x = d1 ∨ ∃ M ∈ (∅ : Finset Line), x ∈ M))).card := card_pos.2 ⟨x0, hx0_in⟩
        omega
    · -- Subgeval ∃ E ∈ OutY met E ≠ T: bouw direct (y0 ∈ D6Y, M0 ⊆ OutY) die PiY dekt en |remD6| ≤ 1 laat!
      push Not at hOut_only_T
      obtain ⟨E0, hE0O, hE0neT⟩ := hOut_only_T
      let PT := PiY ∩ Tpts; let PD := PiY ∩ D6Y
      -- Voor elke t ∈ PT geldt deg_Anc(t) = 0, T ∈ OutY, en ALLE 3 randen {t, d} (d ∈ D6Y) liggen in OutY!
      have hPT_all_out : ∀ t ∈ PT, ∀ d ∈ D6Y, ({t, d} : Line) ∈ OutY := fun t ht d hd => by
        have htP := (mem_inter.1 ht).1; have htT := (mem_inter.1 ht).2
        have htY := (mem_sdiff.1 htT).1; have ho5 := (mem_filter.1 htP).2.1
        obtain ⟨_, _, _, h3o, hAp⟩ := s6_eq1_o5_props g hL h6 hx0S htY ho5
        have hTO : T ∈ OutY := by
          rcases hp_cases hTHp with rfl | hA | hO
          · exact absurd rfl hTne
          · have h2 := (hAp T (mem_thru.2 ⟨hA, (mem_sdiff.1 (hTpts_eq.symm ▸ htT)).1⟩)).1
            rw [hTpts_eq, hTpts3] at h2; omega
          · exact mem_filter.2 ⟨hO, by rw [hTpts_eq]; exact sdiff_subset⟩
        exact h3o T (mem_thru.2 ⟨hTO, (mem_sdiff.1 (hTpts_eq.symm ▸ htT)).1⟩) (by rw [hTpts_eq, hTpts3]) d
          (mem_sdiff.2 ⟨hD6Y_sub hd, fun h => (mem_sdiff.1 (hTpts_eq ▸ h)).2 hd⟩)
      -- PT.card ≤ 2 (want PT.card = 3 ⇒ deg_Anc(t) = 0 voor alle t ∈ Tpts ⇒ alle Anc binnen D6Y ⇒ r ≤ 1 ⇒ R2 = ∅ ⇒ PiY = ∅)!
      have hPT_le2 : PT.card ≤ 2 := by
        by_contra hgt
        have hPT3 : PT = Tpts := eq_of_subset_of_card_le inter_subset_right (by omega)
        have hAnc_in_D : ∀ M ∈ Anc F L, M \ L ⊆ D6Y := fun M hMA z hz => by
          have hzY := s6_eq1_anc_sub_Y g h6 hx0S hMA hz
          by_contra hznotD
          have hzPT : z ∈ PT := hPT3.symm ▸ mem_sdiff.2 ⟨hzY, hznotD⟩
          obtain ⟨_, _, _, _, hAp⟩ := s6_eq1_o5_props g hL h6 hx0S hzY (mem_filter.1 (mem_inter.1 hzPT).1).2.1
          have hM2 := (hAp M (mem_thru.2 ⟨hMA, (mem_sdiff.1 hz).1⟩)).1
          obtain ⟨w, hwML, hwz⟩ := exists_mem_ne (s := M \ L) (by omega) z
          by_cases hwD : w ∈ D6Y
          · have hO := hPT_all_out z hzPT w hwD
            have hEq := g.eq (mem_filter.1 hMA).1 (mem_filter.1 (mem_filter.1 hO).1).1 hwz.symm
              (mem_sdiff.1 hz).1 (mem_sdiff.1 hwML).1 (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
            exact disjoint_left.1 anc_disjoint_out hMA (hEq ▸ (mem_filter.1 hO).1)
          · have hwT : w ∈ T \ L := hTpts_eq.symm ▸ mem_sdiff.2 ⟨s6_eq1_anc_sub_Y g h6 hx0S hMA hwML, hwD⟩
            have hzT : z ∈ T \ L := hTpts_eq.symm ▸ (mem_inter.1 hzPT).2
            have hMT := g.eq (mem_filter.1 hMA).1 (mem_filter.1 hTHp).1 hwz.symm
              (mem_sdiff.1 hz).1 (mem_sdiff.1 hwML).1 (mem_sdiff.1 hzT).1 (mem_sdiff.1 hwT).1
            have hM3 : (M \ L).card = 3 := by rw [hMT, hTpts_eq, hTpts3]
            omega
        obtain ⟨t, htPT⟩ := card_pos.1 (by omega : 0 < PT.card)
        obtain ⟨_, _, a, haR2, _⟩ := mem_filter.1 (mem_inter.1 htPT).1
        have hpd : (thru (Anc F L) a : Set Line).PairwiseDisjoint (fun M => M \ L) := fun M hM N hN hne => by
          rw [Function.onFun, disjoint_left]; intro z hz1 hz2
          exact hne (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1
            (fun (h : z = a) => (mem_sdiff.1 hz1).2 (by rw [h]; exact (mem_filter.1 haR2).1)) (mem_sdiff.1 hz1).1 (mem_thru.1 hM).2 (mem_sdiff.1 hz2).1 (mem_thru.1 hN).2)
        have hsub : (thru (Anc F L) a).biUnion (fun M => M \ L) ⊆ D6Y := fun z hz => by
          obtain ⟨M, hMa, hzM⟩ := mem_biUnion.1 hz; exact hAnc_in_D M (mem_thru.1 hMa).1 hzM
        have hlow : 4 ≤ ((thru (Anc F L) a).biUnion (fun M => M \ L)).card := by
          rw [card_biUnion hpd]
          have hs := card_nsmul_le_sum (thru (Anc F L) a) (fun M => (M \ L).card) 2 fun M hM => two_sdiff g (mem_union_left _ (mem_thru.1 hM).1)
          have hra2 := (mem_filter.1 haR2).2; unfold r at hra2; change (thru (Anc F L) a).card * 2 ≤ _ at hs; omega
        have := hlow.trans ((card_le_card hsub).trans_eq hD3); omega
      -- Hulplemma: elk punt d ∈ PD heeft voor elk punt t0 ∈ Tpts een buur t1 ∈ Tpts.erase t0 met {d, t1} ∈ OutY!
      have hPD_nbr_T : ∀ d ∈ PD, ∀ t0 ∈ Tpts, ∃ t1 ∈ Tpts.erase t0, ({d, t1} : Line) ∈ OutY := fun d hd t0 ht0 => by
        have hdP := (mem_inter.1 hd).1; have hdD := (mem_inter.1 hd).2
        obtain ⟨_, hA1, _, _, hAp⟩ := s6_eq1_o5_props g hL h6 hx0S (hD6Y_sub hdD) (mem_filter.1 hdP).2.1
        have h2t : (Tpts.erase t0).card = 2 := by rw [card_erase_of_mem ht0, hTpts3]
        obtain ⟨u, v, huv, hEq2⟩ := card_eq_two.1 h2t
        have huT : u ∈ Tpts.erase t0 := hEq2 ▸ mem_insert_self _ _
        have hvT : v ∈ Tpts.erase t0 := hEq2 ▸ mem_insert_of_mem (mem_singleton_self _)
        by_cases hA : (thru (Anc F L) d).card = 0
        · obtain ⟨M, hMHY, hMeq⟩ := hpair_HY_D d hdD u (mem_sdiff.1 (mem_of_mem_erase huT)).1 (fun h => (mem_sdiff.1 (mem_of_mem_erase huT)).2 (h ▸ hdD))
          rcases hp_cases (mem_filter.1 hMHY).1 with h | hMA | hO
          · exact absurd h (mem_filter.1 hMHY).2.1
          · exact absurd (card_pos.2 ⟨M, mem_thru.2 ⟨hMA, (mem_sdiff.1 (hMeq.symm ▸ mem_insert_self _ _)).1⟩⟩) (by omega)
          · have hMp : M = {d, u} := by rw [← out_sdiff hO, hMeq]
            exact ⟨u, huT, mem_filter.2 ⟨hMp ▸ hO, hMp ▸ (mem_filter.1 hMHY).2.2⟩⟩
        · obtain ⟨M, hMd⟩ := card_pos.1 (by omega : 0 < (thru (Anc F L) d).card)
          have hMprops := hAp M hMd
          by_cases huM : u ∈ M \ L
          · have hvnot : v ∉ M \ L := fun hvM => by
              have h3 : ({d, u, v} : Finset P) ⊆ M \ L := fun z hz => by
                rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨(mem_thru.1 hMd).2, (mem_sdiff.1 (mem_of_mem_erase (hD6Y_sub hdD))).2⟩
                rcases mem_insert.1 hz with rfl | hz; exact huM; rw [mem_singleton.1 hz]; exact hvM
              have hdu : d ≠ u := fun h => (mem_sdiff.1 (mem_of_mem_erase huT)).2 (h ▸ hdD)
              have hdv : d ≠ v := fun h => (mem_sdiff.1 (mem_of_mem_erase hvT)).2 (h ▸ hdD)
              have hc3 : ({d, u, v} : Finset P).card = 3 := by rw [card_insert_of_notMem (by simp [hdu, hdv]), card_pair huv]
              have := hc3 ▸ card_le_card h3; omega
            exact ⟨v, hvT, hMprops.2 v (mem_sdiff.2 ⟨(mem_sdiff.1 (mem_of_mem_erase hvT)).1, hvnot⟩)⟩
          · exact ⟨u, huT, hMprops.2 u (mem_sdiff.2 ⟨(mem_sdiff.1 (mem_of_mem_erase huT)).1, huM⟩)⟩
      -- Geval 1: PT.card = 2 ({t1, t2}): M0 = {{t1, d2}, {t2, d3}}, y0 = d1 (dekt heel D6Y én PT)!
      by_cases hPT2 : PT.card = 2
      · obtain ⟨t1, t2, ht12, hPTeq⟩ := card_eq_two.1 hPT2
        have ht1PT : t1 ∈ PT := hPTeq ▸ mem_insert_self _ _
        have ht2PT : t2 ∈ PT := hPTeq ▸ mem_insert_of_mem (mem_singleton_self _)
        have h1O := hPT_all_out t1 ht1PT d2 hd2D
        have h2O := hPT_all_out t2 ht2PT d3 hd3D
        have hne_td : ∀ t ∈ PT, ∀ d ∈ D6Y, t ≠ d := fun t ht d hd h => (mem_sdiff.1 (mem_inter.1 ht).2).2 (h ▸ hd)
        have hdisj : Disjoint ({t1, d2} : Line) {t2, d3} := disjoint_left.2 fun z h1 h2 => by
          rcases mem_insert.1 h1 with h1 | h1 <;> rcases mem_insert.1 h2 with h2 | h2
          · exact ht12 (h1.symm.trans h2)
          · exact hne_td t1 ht1PT d3 hd3D (h1.symm.trans (mem_singleton.1 h2))
          · exact hne_td t2 ht2PT d2 hd2D (h2.symm.trans (mem_singleton.1 h1))
          · exact hd23 ((mem_singleton.1 h1).symm.trans (mem_singleton.1 h2))
        refine finish_le1 d1 (hD6Y_sub hd1D) {{t1, d2}, {t2, d3}}
          (fun M hM => by rcases mem_insert.1 hM with rfl | hM; exact h1O; rw [mem_singleton.1 hM]; exact h2O)
          (fun M hM => by
            rcases mem_insert.1 hM with rfl | hM
            · simp [(hne_td t1 ht1PT d1 hd1D).symm, hd12]
            · rw [mem_singleton.1 hM]; simp [(hne_td t2 ht2PT d1 hd1D).symm, hd13])
          (fun A hA B hB hne => by
            rcases mem_insert.1 hA with hA' | hA' <;> rcases mem_insert.1 hB with hB' | hB'
            · exact absurd (hA'.trans hB'.symm) hne
            · rw [hA', mem_singleton.1 hB']; exact hdisj
            · rw [mem_singleton.1 hA', hB']; exact hdisj.symm
            · exact absurd ((mem_singleton.1 hA').trans (mem_singleton.1 hB').symm) hne)
          (fun y hy => by
            by_cases hyD : y ∈ D6Y
            · rcases mem_insert.1 (hD3eq ▸ hyD) with hy1 | hyD; exact Or.inl hy1
              rcases mem_insert.1 hyD with hy2 | hy3
              · exact Or.inr ⟨{t1, d2}, mem_insert_self _ _, hy2 ▸ mem_insert_of_mem (mem_singleton_self _)⟩
              · exact Or.inr ⟨{t2, d3}, mem_insert_of_mem (mem_singleton_self _), (mem_singleton.1 hy3) ▸ mem_insert_of_mem (mem_singleton_self _)⟩
            · have hyPT : y ∈ PT := mem_inter.2 ⟨hy, mem_sdiff.2 ⟨(mem_filter.1 hy).1, hyD⟩⟩
              rcases mem_insert.1 (hPTeq ▸ hyPT) with hy1 | h
              · exact Or.inr ⟨{t1, d2}, mem_insert_self _ _, hy1 ▸ mem_insert_self _ _⟩
              · exact Or.inr ⟨{t2, d3}, mem_insert_of_mem (mem_singleton_self _), (mem_singleton.1 h) ▸ mem_insert_self _ _⟩)
          (by have hE0 : D6Y.filter (fun z => z ≠ d1 ∧ ∀ M ∈ ({{t1, d2}, {t2, d3}} : Finset Line), z ∉ M) = ∅ := by
                rw [eq_empty_iff_forall_notMem]; intro z hz
                rcases mem_insert.1 (hD3eq ▸ (mem_filter.1 hz).1) with h | h
                · exact (mem_filter.1 hz).2.1 h
                rcases mem_insert.1 h with h | h
                · exact (mem_filter.1 hz).2.2 {t1, d2} (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
                · exact (mem_filter.1 hz).2.2 {t2, d3} (mem_insert_of_mem (mem_singleton_self _)) ((mem_singleton.1 h) ▸ mem_insert_of_mem (mem_singleton_self _))
              rw [hE0, card_empty]; omega)
      -- Geval 2: PT.card = 1 ({t1}):
      by_cases hPT1 : PT.card = 1
      · obtain ⟨t1, ht1Eq⟩ := card_eq_one.1 hPT1
        have ht1PT : t1 ∈ PT := ht1Eq ▸ mem_singleton_self t1
        have ht1T : t1 ∈ Tpts := (mem_inter.1 ht1PT).2
        have hne_t1 : ∀ d ∈ D6Y, t1 ≠ d := fun d hd h => (mem_sdiff.1 ht1T).2 (h ▸ hd)
        by_cases hPD3 : PD.card = 3
        · have hPDeq : PD = D6Y := eq_of_subset_of_card_le inter_subset_right (by omega)
          obtain ⟨t2, ht2T, h2O⟩ := hPD_nbr_T d3 (hPDeq.symm ▸ hd3D) t1 ht1T
          have h1O := hPT_all_out t1 ht1PT d2 hd2D
          have hne_t2 : ∀ d ∈ D6Y, t2 ≠ d := fun d hd h => (mem_sdiff.1 (mem_of_mem_erase ht2T)).2 (h ▸ hd)
          have hdisj : Disjoint ({t1, d2} : Line) {d3, t2} := disjoint_left.2 fun z h1 h2 => by
            rcases mem_insert.1 h1 with h1 | h1 <;> rcases mem_insert.1 h2 with h2 | h2
            · exact hne_t1 d3 hd3D (h1.symm.trans h2)
            · exact ne_of_mem_erase ht2T ((mem_singleton.1 h2).symm.trans h1)
            · exact hd23 ((mem_singleton.1 h1).symm.trans h2)
            · exact hne_t2 d2 hd2D ((mem_singleton.1 h2).symm.trans (mem_singleton.1 h1))
          refine finish_le1 d1 (hD6Y_sub hd1D) {{t1, d2}, {d3, t2}}
            (fun M hM => by rcases mem_insert.1 hM with rfl | hM; exact h1O; rw [mem_singleton.1 hM]; exact h2O)
            (fun M hM => by
              rcases mem_insert.1 hM with rfl | hM; simp [(hne_t1 d1 hd1D).symm, hd12]
              rw [mem_singleton.1 hM]; simp [hd13, (hne_t2 d1 hd1D).symm])
            (fun A hA B hB hne => by
              rcases mem_insert.1 hA with hA' | hA' <;> rcases mem_insert.1 hB with hB' | hB'
              · exact absurd (hA'.trans hB'.symm) hne
              · rw [hA', mem_singleton.1 hB']; exact hdisj
              · rw [mem_singleton.1 hA', hB']; exact hdisj.symm
              · exact absurd ((mem_singleton.1 hA').trans (mem_singleton.1 hB').symm) hne)
            (fun y hy => by
              by_cases hyD : y ∈ D6Y
              · rcases mem_insert.1 (hD3eq ▸ hyD) with hy1 | hyD; exact Or.inl hy1
                rcases mem_insert.1 hyD with hy2 | hy3
                · exact Or.inr ⟨{t1, d2}, mem_insert_self _ _, hy2 ▸ mem_insert_of_mem (mem_singleton_self _)⟩
                · exact Or.inr ⟨{d3, t2}, mem_insert_of_mem (mem_singleton_self _), (mem_singleton.1 hy3) ▸ mem_insert_self _ _⟩
              · have hyt : y = t1 := mem_singleton.1 (ht1Eq ▸ mem_inter.2 ⟨hy, mem_sdiff.2 ⟨(mem_filter.1 hy).1, hyD⟩⟩)
                exact Or.inr ⟨{t1, d2}, mem_insert_self _ _, hyt ▸ mem_insert_self _ _⟩)
            (by have hE0 : D6Y.filter (fun z => z ≠ d1 ∧ ∀ M ∈ ({{t1, d2}, {d3, t2}} : Finset Line), z ∉ M) = ∅ := by
                  rw [eq_empty_iff_forall_notMem]; intro z hz
                  rcases mem_insert.1 (hD3eq ▸ (mem_filter.1 hz).1) with h | h; exact (mem_filter.1 hz).2.1 h
                  rcases mem_insert.1 h with h | h
                  · exact (mem_filter.1 hz).2.2 {t1, d2} (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
                  · exact (mem_filter.1 hz).2.2 {d3, t2} (mem_insert_of_mem (mem_singleton_self _)) ((mem_singleton.1 h) ▸ mem_insert_self _ _)
                rw [hE0, card_empty]; omega)
        · -- PD.card ≤ 2: kies z0 ∈ D6Y \ PD, dan D6Y.erase z0 = {p1, p2} bevat PD; zet y0 = p1, M0 = {{t1, p2}}!
          have hPD_lt3 : PD.card < 3 := by have := card_le_card (show PD ⊆ D6Y from inter_subset_right); omega
          obtain ⟨z0, hz0⟩ := card_pos.1 (by rw [card_sdiff_of_subset (show PD ⊆ D6Y from inter_subset_right), hD3]; omega : 0 < (D6Y \ PD).card)
          have hz0D : z0 ∈ D6Y := (mem_sdiff.1 hz0).1
          have h2p : (D6Y.erase z0).card = 2 := by rw [card_erase_of_mem hz0D, hD3]
          obtain ⟨p1, p2, hp12, hpEq⟩ := card_eq_two.1 h2p
          have hp1D : p1 ∈ D6Y := mem_of_mem_erase (hpEq ▸ mem_insert_self _ _)
          have hp2D : p2 ∈ D6Y := mem_of_mem_erase (hpEq ▸ mem_insert_of_mem (mem_singleton_self _))
          have h1O := hPT_all_out t1 ht1PT p2 hp2D
          refine finish_le1 p1 (hD6Y_sub hp1D) {{t1, p2}} (singleton_subset_iff.2 h1O)
            (fun M hM => by rw [mem_singleton.1 hM]; simp [(hne_t1 p1 hp1D).symm, hp12])
            (fun A hA B hB hne => absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne)
            (fun y hy => by
              by_cases hyD : y ∈ D6Y
              · have hyne : y ≠ z0 := fun h => (mem_sdiff.1 hz0).2 (h ▸ mem_inter.2 ⟨hy, hyD⟩)
                rcases mem_insert.1 (hpEq ▸ mem_erase.2 ⟨hyne, hyD⟩) with rfl | h
                · exact Or.inl rfl
                · exact Or.inr ⟨{t1, p2}, mem_singleton_self _, (mem_singleton.1 h) ▸ mem_insert_of_mem (mem_singleton_self _)⟩
              · have hyt : y = t1 := mem_singleton.1 (ht1Eq ▸ mem_inter.2 ⟨hy, mem_sdiff.2 ⟨(mem_filter.1 hy).1, hyD⟩⟩)
                exact Or.inr ⟨{t1, p2}, mem_singleton_self _, hyt ▸ mem_insert_self _ _⟩)
            (by have hsub : D6Y.filter (fun z => z ≠ p1 ∧ ∀ M ∈ ({{t1, p2}} : Finset Line), z ∉ M) ⊆ {z0} := fun z hz => by
                  by_contra hne
                  rcases mem_insert.1 (hpEq ▸ mem_erase.2 ⟨fun h => hne (mem_singleton.2 h), (mem_filter.1 hz).1⟩) with h | h
                  · exact (mem_filter.1 hz).2.1 h
                  · exact (mem_filter.1 hz).2.2 {t1, p2} (mem_singleton_self _) ((mem_singleton.1 h) ▸ mem_insert_of_mem (mem_singleton_self _))
                exact (card_le_card hsub).trans (by rw [card_singleton]))
      -- Geval 3: PT = ∅ (PiY ⊆ D6Y), en E0 ∈ OutY met E0 ≠ T!
      · have hPT0 : PT = ∅ := card_eq_zero.1 (by omega)
        have hPiY_sub_D : PiY ⊆ D6Y := fun y hy => by
          by_contra hnotD; exact notMem_empty y (hPT0 ▸ mem_inter.2 ⟨hy, mem_sdiff.2 ⟨(mem_filter.1 hy).1, hnotD⟩⟩)
        -- E0 ≠ T ⇒ E0 raakt minstens één punt eD ∈ D6Y, dus (E0 \ L).card = 2!
        have hE0_hits_D : ∃ eD ∈ D6Y, eD ∈ E0 := by
          by_contra hno; push Not at hno
          have hsubT : E0 \ L ⊆ T \ L := fun z hz => by
            have hzY := (mem_filter.1 hE0O).2 hz
            exact hTpts_eq.symm ▸ mem_sdiff.2 ⟨hzY, fun hzD => hno z hzD (mem_sdiff.1 hz).1⟩
          have h2 := two_sdiff g (mem_union_right _ (mem_filter.1 hE0O).1)
          obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (by omega : 1 < (E0 \ L).card)
          exact hE0neT (g.eq (mem_filter.1 (mem_filter.1 hE0O).1).1 (mem_filter.1 hTHp).1 huv
            (mem_sdiff.1 hu).1 (mem_sdiff.1 hv).1 (mem_sdiff.1 (hsubT hu)).1 (mem_sdiff.1 (hsubT hv)).1)
        obtain ⟨eD, heDD, heDE0⟩ := hE0_hits_D
        have hE0_2 : (E0 \ L).card = 2 := d6_all_pairs g h6 (mem_of_mem_erase heDD) (out_subset_hp g (mem_filter.1 hE0O).1)
          (fun h => by have := two_sdiff g (mem_union_right _ (mem_filter.1 hE0O).1); rw [h, sdiff_self] at this; simp at this) heDE0
        obtain ⟨eW, heWML, heWne⟩ := exists_mem_ne (s := E0 \ L) (by omega) eD
        have heWY : eW ∈ Y := (mem_filter.1 hE0O).2 heWML
        have hE0_eq : E0 = {eD, eW} := by
          rw [← out_sdiff (mem_filter.1 hE0O).1]
          exact (eq_of_subset_of_card_le (fun z hz => by
            rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨heDE0, (mem_sdiff.1 (mem_of_mem_erase (hD6Y_sub heDD))).2⟩
            rw [mem_singleton.1 hz]; exact heWML) (by rw [card_pair heWne.symm, hE0_2])).symm
        by_cases heWD : eW ∈ D6Y
        · -- E0 = {eD, eW} ⊆ D6Y: kies y0 = het 3e punt van D6Y, M0 = {E0} (dekt heel D6Y)!
          have h1r : ((D6Y.erase eD).erase eW).card = 1 := by
            rw [card_erase_of_mem (mem_erase.2 ⟨heWne, heWD⟩), card_erase_of_mem heDD, hD3]
          obtain ⟨y0, hy0Eq⟩ := card_eq_one.1 h1r
          have hy0D : y0 ∈ D6Y := mem_of_mem_erase (mem_of_mem_erase (hy0Eq ▸ mem_singleton_self y0))
          have hy0ne1 : y0 ≠ eD := ne_of_mem_erase (mem_of_mem_erase (hy0Eq ▸ mem_singleton_self y0))
          have hy0ne2 : y0 ≠ eW := ne_of_mem_erase (hy0Eq ▸ mem_singleton_self y0)
          refine finish_le1 y0 (hD6Y_sub hy0D) {E0} (singleton_subset_iff.2 hE0O)
            (fun M hM => by rw [mem_singleton.1 hM, hE0_eq]; simp [hy0ne1, hy0ne2])
            (fun A hA B hB hne => absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne)
            (fun y hy => by
              have hyD := hPiY_sub_D hy
              by_cases h1 : y = eD; · exact Or.inr ⟨E0, mem_singleton_self _, h1 ▸ heDE0⟩
              by_cases h2 : y = eW; · exact Or.inr ⟨E0, mem_singleton_self _, h2 ▸ (mem_sdiff.1 heWML).1⟩
              · exact Or.inl (mem_singleton.1 (hy0Eq ▸ mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hyD⟩⟩)))
            (by have hEempty : D6Y.filter (fun z => z ≠ y0 ∧ ∀ M ∈ ({E0} : Finset Line), z ∉ M) = ∅ := by
                  rw [eq_empty_iff_forall_notMem]; intro z hz
                  have hz1 : z ≠ eD := fun h => (mem_filter.1 hz).2.2 E0 (mem_singleton_self _) (h ▸ heDE0)
                  have hz2 : z ≠ eW := fun h => (mem_filter.1 hz).2.2 E0 (mem_singleton_self _) (h ▸ (mem_sdiff.1 heWML).1)
                  exact (mem_filter.1 hz).2.1 (mem_singleton.1 (hy0Eq ▸ mem_erase.2 ⟨hz2, mem_erase.2 ⟨hz1, (mem_filter.1 hz).1⟩⟩))
                rw [hEempty, card_empty]; omega)
        · -- E0 = {eD, t0} met t0 = eW ∈ Tpts!
          have ht0T : eW ∈ Tpts := mem_sdiff.2 ⟨heWY, heWD⟩
          have h2r : (D6Y.erase eD).card = 2 := by rw [card_erase_of_mem heDD, hD3]
          obtain ⟨q1, q2, hq12, hqEq⟩ := card_eq_two.1 h2r
          have hq1D : q1 ∈ D6Y := mem_of_mem_erase (hqEq ▸ mem_insert_self _ _)
          have hq2D : q2 ∈ D6Y := mem_of_mem_erase (hqEq ▸ mem_insert_of_mem (mem_singleton_self _))
          have hq1ne : q1 ≠ eD := ne_of_mem_erase (hqEq ▸ mem_insert_self _ _)
          have hq2ne : q2 ≠ eD := ne_of_mem_erase (hqEq ▸ mem_insert_of_mem (mem_singleton_self _))
          by_cases hboth : q1 ∈ PiY ∧ q2 ∈ PiY
          · obtain ⟨t1, ht1T, h2O⟩ := hPD_nbr_T q1 (mem_inter.2 ⟨hboth.1, hq1D⟩) eW ht0T
            have hq1_neW : q1 ≠ eW := fun h => heWD (h ▸ hq1D)
            have hq2_neW : q2 ≠ eW := fun h => heWD (h ▸ hq2D)
            have ht1_neD : t1 ≠ eD := fun h => (mem_sdiff.1 (mem_of_mem_erase ht1T)).2 (h ▸ heDD)
            have ht1_neq2 : t1 ≠ q2 := fun h => (mem_sdiff.1 (mem_of_mem_erase ht1T)).2 (h ▸ hq2D)
            have hdisj : Disjoint E0 {q1, t1} := by
              rw [hE0_eq, disjoint_left]; intro z h1 h2
              rcases mem_insert.1 h1 with h1 | h1 <;> rcases mem_insert.1 h2 with h2 | h2
              · exact hq1ne (h2.symm.trans h1)
              · exact ht1_neD ((mem_singleton.1 h2).symm.trans h1)
              · exact hq1_neW (h2.symm.trans (mem_singleton.1 h1))
              · exact ne_of_mem_erase ht1T ((mem_singleton.1 h2).symm.trans (mem_singleton.1 h1))
            refine finish_le1 q2 (hD6Y_sub hq2D) {E0, {q1, t1}}
              (fun M hM => by rcases mem_insert.1 hM with rfl | hM; exact hE0O; rw [mem_singleton.1 hM]; exact h2O)
              (fun M hM => by
                rcases mem_insert.1 hM with rfl | hM; rw [hE0_eq]; simp [hq2ne, hq2_neW]
                rw [mem_singleton.1 hM]; simp [hq12.symm, ht1_neq2.symm])
              (fun A hA B hB hne => by
                rcases mem_insert.1 hA with hA' | hA' <;> rcases mem_insert.1 hB with hB' | hB'
                · exact absurd (hA'.trans hB'.symm) hne
                · rw [hA', mem_singleton.1 hB']; exact hdisj
                · rw [mem_singleton.1 hA', hB']; exact hdisj.symm
                · exact absurd ((mem_singleton.1 hA').trans (mem_singleton.1 hB').symm) hne)
              (fun y hy => by
                have hyD := hPiY_sub_D hy
                by_cases h1 : y = eD; · exact Or.inr ⟨E0, mem_insert_self _ _, h1 ▸ heDE0⟩
                rcases mem_insert.1 (hqEq ▸ mem_erase.2 ⟨h1, hyD⟩) with h2 | h2
                · exact Or.inr ⟨{q1, t1}, mem_insert_of_mem (mem_singleton_self _), h2 ▸ mem_insert_self _ _⟩
                · exact Or.inl (mem_singleton.1 h2))
              (by have hEempty : D6Y.filter (fun z => z ≠ q2 ∧ ∀ M ∈ ({E0, {q1, t1}} : Finset Line), z ∉ M) = ∅ := by
                    rw [eq_empty_iff_forall_notMem]; intro z hz
                    have hz1 : z ≠ eD := fun h => (mem_filter.1 hz).2.2 E0 (mem_insert_self _ _) (h ▸ heDE0)
                    rcases mem_insert.1 (hqEq ▸ mem_erase.2 ⟨hz1, (mem_filter.1 hz).1⟩) with h | h
                    · exact (mem_filter.1 hz).2.2 {q1, t1} (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
                    · exact (mem_filter.1 hz).2.1 (mem_singleton.1 h)
                  rw [hEempty, card_empty]; omega)
          · -- Hoogstens één van {q1, q2} zit in PiY: kies y0 = die ene (of q1 als geen van beide), M0 = {E0}!
            have hex_y0 : ∃ y0 q_rem : P, (y0 = q1 ∧ q_rem = q2 ∨ y0 = q2 ∧ q_rem = q1) ∧ q_rem ∉ PiY := by
              by_cases h2p : q2 ∈ PiY
              · exact ⟨q2, q1, Or.inr ⟨rfl, rfl⟩, fun h1p => hboth ⟨h1p, h2p⟩⟩
              · exact ⟨q1, q2, Or.inl ⟨rfl, rfl⟩, h2p⟩
            obtain ⟨y0, q_rem, hyq, hqrNot⟩ := hex_y0
            have hy0D : y0 ∈ D6Y := by rcases hyq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hq1D; exact hq2D
            have hy0neE : y0 ≠ eD := by rcases hyq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hq1ne; exact hq2ne
            have hy0neW : y0 ≠ eW := fun h => heWD (h ▸ hy0D)
            have hD6_eq3 : D6Y = {eD, y0, q_rem} := by
              rw [← insert_erase heDD, hqEq]; rcases hyq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl
              rw [pair_comm]
            refine finish_le1 y0 (hD6Y_sub hy0D) {E0} (singleton_subset_iff.2 hE0O)
              (fun M hM => by rw [mem_singleton.1 hM, hE0_eq]; simp [hy0neE, hy0neW])
              (fun A hA B hB hne => absurd ((mem_singleton.1 hA).trans (mem_singleton.1 hB).symm) hne)
              (fun y hy => by
                rcases mem_insert.1 (hD6_eq3 ▸ hPiY_sub_D hy) with rfl | h
                · exact Or.inr ⟨E0, mem_singleton_self _, heDE0⟩
                rcases mem_insert.1 h with rfl | h
                · exact Or.inl rfl
                · exact absurd ((mem_singleton.1 h) ▸ hy) hqrNot)
              (by have hsub : D6Y.filter (fun z => z ≠ y0 ∧ ∀ M ∈ ({E0} : Finset Line), z ∉ M) ⊆ {q_rem} := fun z hz => by
                    rcases mem_insert.1 (hD6_eq3 ▸ (mem_filter.1 hz).1) with h | h
                    · exact absurd (h ▸ heDE0) ((mem_filter.1 hz).2.2 E0 (mem_singleton_self _))
                    rcases mem_insert.1 h with h | h
                    · exact absurd h (mem_filter.1 hz).2.1
                    · exact h
                  exact (card_le_card hsub).trans (by rw [card_singleton]))
  · -- Geval |D6Y| = 6 (D6 = univ \ L, H_Y = K₆)!
    have hD6all : D6 F L = univ \ L := eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_outside_seven h6, hD6_card, hD6])
    have hpair_HY : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ∃ M ∈ HY, M \ L = {u, v} := fun u hu v hv huv => by
      obtain ⟨N, hNH, hNL, hNeq⟩ := d6_pair_line g h6 (hD6all.symm ▸ mem_of_mem_erase hu) (mem_sdiff.1 (mem_of_mem_erase hv)).2 huv
      refine ⟨N, mem_filter.2 ⟨hNH, hNL, by rw [hNeq]; intro z hz; rcases mem_insert.1 hz with rfl | hz; exact hu; rw [mem_singleton.1 hz]; exact hv⟩, hNeq⟩
    have hOutY_two : ∀ M ∈ OutY, (M \ L).card = 2 := fun M hM => by
      have hO := (mem_filter.1 hM).1; have h2 := two_sdiff g (mem_union_right _ hO)
      obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < (M \ L).card)
      exact d6_all_pairs g h6 (hD6all.symm ▸ mem_of_mem_erase ((mem_filter.1 hM).2 hu))
        (out_subset_hp g hO) (fun h => by rw [h, sdiff_self] at h2; simp at h2) (mem_sdiff.1 hu).1
    by_cases hm2 : ∃ E1 ∈ OutY, ∃ E2 ∈ OutY, Disjoint E1 E2
    · -- OutY heeft een 2-matching {E1, E2}: vind altijd (y0, M0) met |M0| = 2 die PiY dekt (laat |remD6| = 1)!
      obtain ⟨E1, hE1, E2, hE2, hdisj12⟩ := hm2
      have hE1_2 := hOutY_two E1 hE1; have hE2_2 := hOutY_two E2 hE2
      have hE1s := out_sdiff (mem_filter.1 hE1).1; have hE2s := out_sdiff (mem_filter.1 hE2).1
      have hE1subY : E1 ⊆ Y := hE1s ▸ (mem_filter.1 hE1).2
      have hE2subY : E2 ⊆ Y := hE2s ▸ (mem_filter.1 hE2).2
      have hU4 : (E1 ∪ E2).card = 4 := by rw [card_union_of_disjoint hdisj12, ← hE1s, ← hE2s, hE1_2, hE2_2]
      have hR2c : (Y \ (E1 ∪ E2)).card = 2 := by rw [card_sdiff_of_subset (union_subset hE1subY hE2subY), hY6, hU4]
      obtain ⟨r1, r2, hr12, hR2eq⟩ := card_eq_two.1 hR2c
      have hr1Y : r1 ∈ Y := (mem_sdiff.1 (hR2eq ▸ mem_insert_self _ _)).1
      have hr2Y : r2 ∈ Y := (mem_sdiff.1 (hR2eq ▸ mem_insert_of_mem (mem_singleton_self _))).1
      have hr1not : r1 ∉ E1 ∧ r1 ∉ E2 := by
        have h := (mem_sdiff.1 (hR2eq ▸ mem_insert_self _ _)).2
        exact ⟨fun h1 => h (mem_union_left _ h1), fun h2 => h (mem_union_right _ h2)⟩
      have hr2not : r2 ∉ E1 ∧ r2 ∉ E2 := by
        have h := (mem_sdiff.1 (hR2eq ▸ mem_insert_of_mem (mem_singleton_self _))).2
        exact ⟨fun h1 => h (mem_union_left _ h1), fun h2 => h (mem_union_right _ h2)⟩
      -- Hulpfunctie: zodra y0 ∈ Y en M0 = {A, B} ⊆ OutY disjunct y0 mijdt en PiY dekt, geldt |remD6| = 1 ⇒ finish_le1!
      have finish_m2 : ∀ (y0 : P) (hy0Y : y0 ∈ Y) (A B : Line), A ∈ OutY → B ∈ OutY →
          y0 ∉ A → y0 ∉ B → Disjoint A B → (∀ y ∈ PiY, y = y0 ∨ y ∈ A ∨ y ∈ B) → EFL13Completion.Colorable F := by
        intro y0 hy0Y A B hAO hBO hyA hyB hAB hcovP
        have hAs := out_sdiff (mem_filter.1 hAO).1; have hBs := out_sdiff (mem_filter.1 hBO).1
        have hAsub : A ⊆ Y.erase y0 := fun z hz => mem_erase.2 ⟨fun h => hyA (h ▸ hz), (mem_filter.1 hAO).2 (hAs.symm ▸ hz)⟩
        have hBsub : B ⊆ Y.erase y0 := fun z hz => mem_erase.2 ⟨fun h => hyB (h ▸ hz), (mem_filter.1 hBO).2 (hBs.symm ▸ hz)⟩
        refine finish_le1 y0 hy0Y {A, B}
          (fun M hM => by rcases mem_insert.1 hM with rfl | hM; exact hAO; rw [mem_singleton.1 hM]; exact hBO)
          (fun M hM => by rcases mem_insert.1 hM with rfl | hM; exact hyA; rw [mem_singleton.1 hM]; exact hyB)
          (fun X hX Z hZ hne => by
            rcases mem_insert.1 hX with h1 | h1 <;> rcases mem_insert.1 hZ with h2 | h2
            · exact absurd (h1.trans h2.symm) hne
            · rw [h1, mem_singleton.1 h2]; exact hAB
            · rw [mem_singleton.1 h1, h2]; exact hAB.symm
            · exact absurd ((mem_singleton.1 h1).trans (mem_singleton.1 h2).symm) hne)
          (fun y hy => by
            rcases hcovP y hy with h | h | h
            · exact Or.inl h
            · exact Or.inr ⟨A, mem_insert_self _ _, h⟩
            · exact Or.inr ⟨B, mem_insert_of_mem (mem_singleton_self _), h⟩)
          (by have hsub : D6Y.filter (fun z => z ≠ y0 ∧ ∀ M ∈ ({A, B} : Finset Line), z ∉ M) ⊆ (Y.erase y0) \ (A ∪ B) := fun z hz => by
                refine mem_sdiff.2 ⟨mem_erase.2 ⟨(mem_filter.1 hz).2.1, hD6Y_sub (mem_filter.1 hz).1⟩, fun h => ?_⟩
                rcases mem_union.1 h with h1 | h2
                · exact (mem_filter.1 hz).2.2 A (mem_insert_self _ _) h1
                · exact (mem_filter.1 hz).2.2 B (mem_insert_of_mem (mem_singleton_self _)) h2
              have hc : ((Y.erase y0) \ (A ∪ B)).card = 1 := by
                rw [card_sdiff_of_subset (union_subset hAsub hBsub), card_erase_of_mem hy0Y, hY6,
                    card_union_of_disjoint hAB, ← hAs, ← hBs, hOutY_two A hAO, hOutY_two B hBO]
              exact (card_le_card hsub).trans_eq hc)
      -- 3 korte gevallen op basis van PiY:
      by_cases hcase1 : (PiY \ (E1 ∪ E2)).card ≤ 1
      · -- Hoogstens 1 punt van PiY buiten E1 ∪ E2: kies y0 = dat punt (of r1), M0 = {E1, E2}!
        have hy0_ex : ∃ y0 ∈ Y, y0 ∉ E1 ∧ y0 ∉ E2 ∧ ∀ y ∈ PiY, y = y0 ∨ y ∈ E1 ∨ y ∈ E2 := by
          by_cases h0 : (PiY \ (E1 ∪ E2)).card = 0
          · refine ⟨r1, hr1Y, hr1not.1, hr1not.2, fun y hy => ?_⟩
            by_contra hno; push Not at hno
            exact absurd (card_pos.2 ⟨y, mem_sdiff.2 ⟨hy, fun h => by rcases mem_union.1 h with h1 | h2; exact hno.2.1 h1; exact hno.2.2 h2⟩⟩) (by omega)
          · have h1 : (PiY \ (E1 ∪ E2)).card = 1 := by omega
            obtain ⟨y0, hy0Eq⟩ := card_eq_one.1 h1
            have hy0m := hy0Eq ▸ mem_singleton_self y0
            have hy0not := (mem_sdiff.1 hy0m).2
            refine ⟨y0, (mem_filter.1 (mem_sdiff.1 hy0m).1).1, fun h => hy0not (mem_union_left _ h), fun h => hy0not (mem_union_right _ h), fun y hy => ?_⟩
            by_cases h12 : y ∈ E1 ∪ E2
            · rcases mem_union.1 h12 with h1' | h2'; exact Or.inr (Or.inl h1'); exact Or.inr (Or.inr h2')
            · exact Or.inl (mem_singleton.1 (hy0Eq ▸ mem_sdiff.2 ⟨hy, h12⟩))
        obtain ⟨y0, hy0Y, hy1, hy2, hcov⟩ := hy0_ex
        exact finish_m2 y0 hy0Y E1 E2 hE1 hE2 hy1 hy2 hdisj12 hcov
      · -- Zowel r1 als r2 liggen in PiY!
        have hr1P : r1 ∈ PiY := by
          by_contra hnot
          have hsub : PiY \ (E1 ∪ E2) ⊆ {r2} := fun z hz => by
            have hzR : z ∈ ({r1, r2} : Finset P) := hR2eq ▸ mem_sdiff.2 ⟨(mem_filter.1 (mem_sdiff.1 hz).1).1, (mem_sdiff.1 hz).2⟩
            rcases mem_insert.1 hzR with rfl | h; exact absurd (mem_sdiff.1 hz).1 hnot; exact h
          exact hcase1 ((card_le_card hsub).trans (by rw [card_singleton]))
        have hr2P : r2 ∈ PiY := by
          by_contra hnot
          have hsub : PiY \ (E1 ∪ E2) ⊆ {r1} := fun z hz => by
            have hzR : z ∈ ({r1, r2} : Finset P) := hR2eq ▸ mem_sdiff.2 ⟨(mem_filter.1 (mem_sdiff.1 hz).1).1, (mem_sdiff.1 hz).2⟩
            rcases mem_insert.1 hzR with h | h; exact mem_singleton.2 h; exact absurd ((mem_singleton.1 h) ▸ (mem_sdiff.1 hz).1) hnot
          exact hcase1 ((card_le_card hsub).trans (by rw [card_singleton]))
        -- Elk punt p ∈ PiY heeft deg_{OutY}(p) = 4, dus voor elke 2-verzameling S ⊆ Y.erase p bestaat v ∈ S met {p, v} ∈ OutY!
        have hPiY_hit2 : ∀ p ∈ PiY, ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → u ≠ p → v ≠ p → ({p, u} : Line) ∈ OutY ∨ ({p, v} : Line) ∈ OutY := by
          intro p hp u hu v hv huv hup hvp
          obtain ⟨_, hA1, _, _, hAp⟩ := s6_eq1_o5_props g hL h6 hx0S (mem_filter.1 hp).1 (mem_filter.1 hp).2.1
          by_cases h0 : (thru (Anc F L) p).card = 0
          · obtain ⟨M, hMHY, hMeq⟩ := hpair_HY p (mem_filter.1 hp).1 u hu hup.symm
            rcases hp_cases (mem_filter.1 hMHY).1 with h | hMA | hO
            · exact absurd h (mem_filter.1 hMHY).2.1
            · exact absurd (card_pos.2 ⟨M, mem_thru.2 ⟨hMA, (mem_sdiff.1 (hMeq.symm ▸ mem_insert_self _ _)).1⟩⟩) (by omega)
            · have hMp : M = {p, u} := by rw [← out_sdiff hO, hMeq]
              exact Or.inl (mem_filter.2 ⟨hMp ▸ hO, hMp ▸ (mem_filter.1 hMHY).2.2⟩)
          · obtain ⟨M, hMp⟩ := card_pos.1 (by omega : 0 < (thru (Anc F L) p).card)
            have hMpr := hAp M hMp
            by_cases huM : u ∈ M \ L
            · have hvnot : v ∉ M \ L := fun hvM => by
                have h3 : ({p, u, v} : Finset P) ⊆ M \ L := fun z hz => by
                  rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨(mem_thru.1 hMp).2, (mem_sdiff.1 (mem_of_mem_erase (mem_filter.1 hp).1)).2⟩
                  rcases mem_insert.1 hz with rfl | hz; exact huM; rw [mem_singleton.1 hz]; exact hvM
                have hc3 : ({p, u, v} : Finset P).card = 3 := by rw [card_insert_of_notMem (by simp [hup.symm, hvp.symm]), card_pair huv]
                have := hc3 ▸ card_le_card h3; omega
              exact Or.inr (hMpr.2 v (mem_sdiff.2 ⟨hv, hvnot⟩))
            · exact Or.inl (hMpr.2 u (mem_sdiff.2 ⟨hu, huM⟩))
        -- Kies y0 = r1! Dan S = PiY.erase r1 heeft 1 ≤ S.card ≤ 3 en r2 ∈ S!
        let S := PiY.erase r1
        have hS_le3 : S.card ≤ 3 := by rw [card_erase_of_mem hr1P]; omega
        obtain ⟨M0, hM0sub, hM0ny0, hM0pd, hM0cov⟩ := s6_eq1_exists_m0_for_y0 g hL h6 hx0S r1 hr1Y S
          (erase_subset_erase r1 (filter_subset _ _)) hS_le3 (fun p hp => (mem_filter.1 (mem_of_mem_erase hp)).2.1)
        -- M0 ⊆ OutY bestaat uit paarsgewijs disjuncte 2-lijnen in Y.erase r1, dus |M0| ∈ {1, 2}!
        have hM0_pos : 1 ≤ M0.card := by
          obtain ⟨M, hM, _⟩ := hM0cov r2 (mem_erase.2 ⟨hr12.symm, hr2P⟩); exact card_pos.2 ⟨M, hM⟩
        have hM0_le2 : M0.card ≤ 2 := by
          have hpd : (M0 : Set Line).PairwiseDisjoint id := fun A hA B hB hne => hM0pd A hA B hB hne
          have hsub : M0.biUnion id ⊆ Y.erase r1 := fun z hz => by
            obtain ⟨M, hM, hzM⟩ := mem_biUnion.1 hz
            exact mem_erase.2 ⟨fun h => hM0ny0 M hM (h ▸ hzM), (mem_filter.1 (hM0sub hM)).2 ((out_sdiff (mem_filter.1 (hM0sub hM)).1).symm ▸ hzM)⟩
          have hlow : 2 * M0.card ≤ (M0.biUnion id).card := by
            rw [card_biUnion hpd]
            have hc : ∑ M ∈ M0, (id M).card = ∑ _M ∈ M0, 2 := sum_congr rfl fun M hM => by
              dsimp only [id]; rw [← out_sdiff (mem_filter.1 (hM0sub hM)).1]; exact hOutY_two M (hM0sub hM)
            rw [hc, sum_const]; change 2 * M0.card ≤ M0.card * 2; omega
          have := hlow.trans (card_le_card hsub); rw [card_erase_of_mem hr1Y, hY6] at this; omega
        by_cases hM0_2 : M0.card = 2
        · obtain ⟨A, B, hABne, hM0eq⟩ := card_eq_two.1 hM0_2
          have hA : A ∈ M0 := hM0eq ▸ mem_insert_self _ _; have hB : B ∈ M0 := hM0eq ▸ mem_insert_of_mem (mem_singleton_self _)
          exact finish_m2 r1 hr1Y A B (hM0sub hA) (hM0sub hB) (hM0ny0 A hA) (hM0ny0 B hB) (hM0pd A hA B hB hABne) (fun y hy => by
            by_cases h : y = r1; exact Or.inl h
            obtain ⟨M, hM, hyM⟩ := hM0cov y (mem_erase.2 ⟨h, hy⟩)
            rcases mem_insert.1 (hM0eq ▸ hM) with rfl | h'; exact Or.inr (Or.inl hyM); exact Or.inr (Or.inr ((mem_singleton.1 h') ▸ hyM)))
        · -- |M0| = 1 (M0 = {A}): dus S ⊆ A (2 punten, want |A| = 2)!
          -- Als S = {r2} (PiY = {r1, r2}): gebruik E2 met een rand {r2, v} (v ∈ E1)!
          -- Als S = {r2, p2} (A = {r2, p2}): er blijven 3 punten R3 = Y \ {r1, r2, p2}; of een rand van R3 in OutY,
          -- of r2 en p2 hebben elk ≥ 2 OutY-buren in R3 ⇒ disjuncte match {r2, q1}, {p2, q2}!
          have hM0_1 : M0.card = 1 := by omega
          obtain ⟨A, hAeq⟩ := card_eq_one.1 hM0_1
          have hAO : A ∈ OutY := hM0sub (hAeq ▸ mem_singleton_self A)
          have hr1notA : r1 ∉ A := hM0ny0 A (hAeq ▸ mem_singleton_self A)
          have hAsub : A ⊆ Y.erase r1 := fun z hz => mem_erase.2 ⟨fun h => hr1notA (h ▸ hz), (mem_filter.1 hAO).2 ((out_sdiff (mem_filter.1 hAO).1).symm ▸ hz)⟩
          have hA2 : A.card = 2 := by rw [← out_sdiff (mem_filter.1 hAO).1]; exact hOutY_two A hAO
          have hSsubA : S ⊆ A := fun p hp => by
            obtain ⟨M, hM, hpM⟩ := hM0cov p hp; exact (mem_singleton.1 (hAeq ▸ hM)) ▸ hpM
          by_cases hS1 : S.card = 1
          · -- S = {r2}: gebruik E2 samen met {r2, v} voor v ∈ E1!
            have hSeq : S = {r2} := (eq_of_subset_of_card_le (singleton_subset_iff.2 (mem_erase.2 ⟨hr12.symm, hr2P⟩)) (by rw [card_singleton, hS1])).symm
            obtain ⟨u1, v1, huv1, hE1eq⟩ := card_eq_two.1 (by rw [← hE1s]; exact hE1_2 : E1.card = 2)
            have hu1Y : u1 ∈ Y := hE1subY (hE1eq ▸ mem_insert_self _ _)
            have hv1Y : v1 ∈ Y := hE1subY (hE1eq ▸ mem_insert_of_mem (mem_singleton_self _))
            have hu1r2 : u1 ≠ r2 := fun h => hr2not.1 (h ▸ hE1eq ▸ mem_insert_self _ _)
            have hv1r2 : v1 ≠ r2 := fun h => hr2not.1 (h ▸ hE1eq ▸ mem_insert_of_mem (mem_singleton_self _))
            have hu1r1 : r1 ≠ u1 := fun h => hr1not.1 (h ▸ hE1eq ▸ mem_insert_self _ _)
            have hv1r1 : r1 ≠ v1 := fun h => hr1not.1 (h ▸ hE1eq ▸ mem_insert_of_mem (mem_singleton_self _))
            rcases hPiY_hit2 r2 hr2P u1 hu1Y v1 hv1Y huv1 hu1r2 hv1r2 with hO | hO
            · exact finish_m2 r1 hr1Y {r2, u1} E2 hO hE2
                (by simp [hr12, hu1r1]) hr1not.2
                (disjoint_left.2 fun z h1 h2 => by
                  rcases mem_insert.1 h1 with rfl | h1; exact hr2not.2 h2
                  exact disjoint_left.1 hdisj12 (hE1eq ▸ (mem_singleton.1 h1) ▸ mem_insert_self _ _) h2)
                (fun y hy => by
                  by_cases h : y = r1; exact Or.inl h
                  have hy2 : y = r2 := mem_singleton.1 (hSeq ▸ (mem_erase.2 ⟨h, hy⟩ : y ∈ S))
                  exact Or.inr (Or.inl (hy2 ▸ mem_insert_self _ _)))
            · exact finish_m2 r1 hr1Y {r2, v1} E2 hO hE2
                (by simp [hr12, hv1r1]) hr1not.2
                (disjoint_left.2 fun z h1 h2 => by
                  rcases mem_insert.1 h1 with rfl | h1; exact hr2not.2 h2
                  exact disjoint_left.1 hdisj12 (hE1eq ▸ (mem_singleton.1 h1) ▸ mem_insert_of_mem (mem_singleton_self _)) h2)
                (fun y hy => by
                  by_cases h : y = r1; exact Or.inl h
                  have hy2 : y = r2 := mem_singleton.1 (hSeq ▸ (mem_erase.2 ⟨h, hy⟩ : y ∈ S))
                  exact Or.inr (Or.inl (hy2 ▸ mem_insert_self _ _)))
          · -- S.card = 2 (S = A = {r2, p2}): kies q1 ∈ R3 met {r2, q1} ∈ OutY en q2 ∈ R3.erase q1 met {p2, q2} ∈ OutY!
            have hr2S : r2 ∈ S := mem_erase.2 ⟨hr12.symm, hr2P⟩
            have hS2 : S.card = 2 := le_antisymm ((card_le_card hSsubA).trans_eq hA2) (by
              have := card_pos.2 ⟨r2, hr2S⟩; omega)
            have hSeqA : S = A := eq_of_subset_of_card_le hSsubA (by omega)
            have hp2c : (S.erase r2).card = 1 := by rw [card_erase_of_mem hr2S, hS2]
            obtain ⟨p2, hp2Eq⟩ := card_eq_one.1 hp2c
            have hp2S : p2 ∈ S := mem_of_mem_erase (hp2Eq ▸ mem_singleton_self p2)
            have hp2P : p2 ∈ PiY := mem_of_mem_erase hp2S
            have hp2r1 : p2 ≠ r1 := ne_of_mem_erase hp2S
            have hp2r2 : p2 ≠ r2 := ne_of_mem_erase (hp2Eq ▸ mem_singleton_self p2)
            have hSeq2 : S = {r2, p2} := by rw [← insert_erase hr2S, hp2Eq]
            let R3 := (Y.erase r1) \ S
            have hR3c : R3.card = 3 := by rw [card_sdiff_of_subset (hSeqA ▸ hAsub), card_erase_of_mem hr1Y, hY6, hS2]
            obtain ⟨x1, hx1, x2, hx2, hx12⟩ := one_lt_card.1 (by omega : 1 < R3.card)
            have hx1Y := mem_of_mem_erase (mem_sdiff.1 hx1).1; have hx2Y := mem_of_mem_erase (mem_sdiff.1 hx2).1
            have hx1r2 : x1 ≠ r2 := fun h => (mem_sdiff.1 hx1).2 (h ▸ mem_erase.2 ⟨hr12.symm, hr2P⟩)
            have hx2r2 : x2 ≠ r2 := fun h => (mem_sdiff.1 hx2).2 (h ▸ mem_erase.2 ⟨hr12.symm, hr2P⟩)
            have hex_q1 : ∃ q1 ∈ R3, ({r2, q1} : Line) ∈ OutY := by
              rcases hPiY_hit2 r2 hr2P x1 hx1Y x2 hx2Y hx12 hx1r2 hx2r2 with h | h
              · exact ⟨x1, hx1, h⟩
              · exact ⟨x2, hx2, h⟩
            obtain ⟨q1, hq1R, hq1O⟩ := hex_q1
            have hR2rem : (R3.erase q1).card = 2 := by rw [card_erase_of_mem hq1R, hR3c]
            obtain ⟨z1, z2, hz12, hzEq⟩ := card_eq_two.1 hR2rem
            have hz1R : z1 ∈ R3.erase q1 := hzEq ▸ mem_insert_self _ _
            have hz2R : z2 ∈ R3.erase q1 := hzEq ▸ mem_insert_of_mem (mem_singleton_self _)
            have hz1p2 : z1 ≠ p2 := fun h => (mem_sdiff.1 (mem_of_mem_erase hz1R)).2 (h ▸ hp2S)
            have hz2p2 : z2 ≠ p2 := fun h => (mem_sdiff.1 (mem_of_mem_erase hz2R)).2 (h ▸ hp2S)
            have hex_q2 : ∃ q2 ∈ R3.erase q1, ({p2, q2} : Line) ∈ OutY := by
              rcases hPiY_hit2 p2 hp2P z1 (mem_of_mem_erase (mem_sdiff.1 (mem_of_mem_erase hz1R)).1)
                  z2 (mem_of_mem_erase (mem_sdiff.1 (mem_of_mem_erase hz2R)).1) hz12 hz1p2 hz2p2 with h | h
              · exact ⟨z1, hz1R, h⟩
              · exact ⟨z2, hz2R, h⟩
            obtain ⟨q2, hq2R, hq2O⟩ := hex_q2
            have hq1r1 : q1 ≠ r1 := ne_of_mem_erase (mem_sdiff.1 hq1R).1
            have hq2r1 : q2 ≠ r1 := ne_of_mem_erase (mem_sdiff.1 (mem_of_mem_erase hq2R)).1
            have hq1p2 : q1 ≠ p2 := fun h => (mem_sdiff.1 hq1R).2 (h ▸ hp2S)
            have hq2r2 : q2 ≠ r2 := fun h => (mem_sdiff.1 (mem_of_mem_erase hq2R)).2 (h ▸ mem_erase.2 ⟨hr12.symm, hr2P⟩)
            exact finish_m2 r1 hr1Y {r2, q1} {p2, q2} hq1O hq2O
              (by simp [hr12, hq1r1.symm]) (by simp [hp2r1.symm, hq2r1.symm])
              (disjoint_left.2 fun z h1 h2 => by
                rcases mem_insert.1 h1 with h1 | h1 <;> rcases mem_insert.1 h2 with h2 | h2
                · exact hp2r2 (h2.symm.trans h1)
                · exact hq2r2 ((mem_singleton.1 h2).symm.trans h1)
                · exact hq1p2 ((mem_singleton.1 h1).symm.trans h2)
                · exact ne_of_mem_erase hq2R ((mem_singleton.1 h2).symm.trans (mem_singleton.1 h1)))
              (fun y hy => by
                by_cases h : y = r1; exact Or.inl h
                have hyS : y ∈ S := mem_erase.2 ⟨h, hy⟩
                rcases mem_insert.1 (hSeq2 ▸ hyS) with hy2 | h'
                · exact Or.inr (Or.inl (hy2 ▸ mem_insert_self _ _))
                · exact Or.inr (Or.inr ((mem_singleton.1 h') ▸ mem_insert_self _ _)))
    · -- OutY heeft GEEN 2-matching: bewijs dat u = 1 (want ster of driehoek of leeg dwingt |Used| ≥ 5!), dan k6_onefact_colorable!
      push Not at hm2
      have hu1 : u F L = 1 := by
        have hAnc_get : ∀ M ∈ Anc F L, ∃ a ∈ Used, M ∈ thru (Anc F L) a := fun M hMA => by
          obtain ⟨a, haM, haL⟩ := not_disjoint_iff.1 (mem_filter.1 hMA).2.2.1
          exact ⟨a, mem_filter.2 ⟨haL, card_pos.2 ⟨M, mem_thru.2 ⟨hMA, haM⟩⟩⟩, mem_thru.2 ⟨hMA, haM⟩⟩
        have hAnc_uniq : ∀ M ∈ Anc F L, ∀ a b : P, a ∈ L → b ∈ L → a ∈ M → b ∈ M → a = b := fun M hMA a b haL hbL haM hbM => by
          by_contra hne; exact (mem_filter.1 hMA).2.1 (g.eq (mem_filter.1 hMA).1 hL hne haM hbM haL hbL)
        have hUsed_ge5_of_vert : ∀ z ∈ Y, (thru OutY z).card = 0 → 5 ≤ Used.card := fun z hz hnoO => by
          have h6z := (mem_filter.1 (hD6all.symm ▸ mem_of_mem_erase hz)).2
          have hpair0 : ({x0, z} : Line) ∈ thru (Out F L) z :=
            mem_thru.2 ⟨s6_pair_out g hL h6 hx0S (mem_sdiff.1 (mem_of_mem_erase hz)).2 (ne_of_mem_erase hz).symm, mem_insert_of_mem (mem_singleton_self _)⟩
          have hOutEq : thru OutY z = (thru (Out F L) z).erase {x0, z} := by
            ext M; simp only [thru, OutY, mem_filter, mem_erase]; constructor
            · rintro ⟨⟨hMO, hsub⟩, hzM⟩
              exact ⟨fun h => ne_of_mem_erase (hsub (mem_sdiff.2 ⟨h ▸ mem_insert_self _ _, (mem_s6.1 hx0S).1⟩)) rfl, hMO, hzM⟩
            · rintro ⟨hne, hMO, hzM⟩
              refine ⟨⟨hMO, fun w hw => mem_erase.2 ⟨fun hwx => hne (g.eq (mem_filter.1 hMO).1 (mem_filter.1 (mem_thru.1 hpair0).1).1 (ne_of_mem_erase hz).symm
                (hwx ▸ (mem_sdiff.1 hw).1) hzM (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))),
                mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hw).2⟩⟩⟩, hzM⟩
          have hpos : 0 < (thru (Out F L) z).card := card_pos.2 ⟨_, hpair0⟩
          have hA5 : (thru (Anc F L) z).card = 5 := by rw [hOutEq, card_erase_of_mem hpair0] at hnoO; unfold o at h6z; omega
          rw [← hA5]
          refine countVia (thru (Anc F L) z) Used (fun M a => M ∈ thru (Anc F L) a)
            (fun M hM => hAnc_get M (mem_thru.1 hM).1) (fun M1 h1 M2 h2 a ha h1a h2a =>
              g.eq (mem_filter.1 (mem_thru.1 h1).1).1 (mem_filter.1 (mem_thru.1 h2).1).1
                (fun (h : z = a) => (mem_sdiff.1 (mem_of_mem_erase hz)).2 (by rw [h]; exact (mem_filter.1 ha).1))
                (mem_thru.1 h1).2 (mem_thru.1 h1a).2 (mem_thru.1 h2).2 (mem_thru.1 h2a).2)
        have hUsed_ge5_of_star : ∀ y0 ∈ Y, (∀ M ∈ OutY, y0 ∈ M) → 5 ≤ Used.card := fun y0 hy0 hstar => by
          let K5 := Y.erase y0
          have hK5_5 : K5.card = 5 := by rw [card_erase_of_mem hy0, hY6]
          let AncK5 (a : P) := (thru (Anc F L) a).filter (fun M => M \ L ⊆ K5)
          have hle2 : ∀ a ∈ Used, (AncK5 a).card ≤ 2 := fun a ha => by
            have hpd : (AncK5 a : Set Line).PairwiseDisjoint (fun M => M \ L) := fun M hM N hN hne => by
              rw [Function.onFun, disjoint_left]; intro z hz1 hz2
              exact hne (g.eq (mem_filter.1 (mem_thru.1 (mem_filter.1 hM).1).1).1 (mem_filter.1 (mem_thru.1 (mem_filter.1 hN).1).1).1
                (fun (h : z = a) => (mem_sdiff.1 hz1).2 (by rw [h]; exact (mem_filter.1 ha).1))
                (mem_sdiff.1 hz1).1 (mem_thru.1 (mem_filter.1 hM).1).2 (mem_sdiff.1 hz2).1 (mem_thru.1 (mem_filter.1 hN).1).2)
            have hsub : (AncK5 a).biUnion (fun M => M \ L) ⊆ K5 := fun z hz => by
              obtain ⟨M, hM, hzM⟩ := mem_biUnion.1 hz; exact (mem_filter.1 hM).2 hzM
            have h2 : 2 * (AncK5 a).card ≤ ((AncK5 a).biUnion (fun M => M \ L)).card := by
              rw [card_biUnion hpd]
              have hs := card_nsmul_le_sum (AncK5 a) (fun M => (M \ L).card) 2 fun M hM => two_sdiff g (mem_union_left _ (mem_thru.1 (mem_filter.1 hM).1).1)
              change (AncK5 a).card * 2 ≤ _ at hs; omega
            have := h2.trans ((card_le_card hsub).trans_eq hK5_5); omega
          have hge10 : 10 ≤ ∑ a ∈ Used, (AncK5 a).card := by
            have hdisj : (Used : Set P).PairwiseDisjoint AncK5 := fun a ha b hb hab => by
              rw [Function.onFun, disjoint_left]; intro M h1 h2
              exact hab (hAnc_uniq M (mem_thru.1 (mem_filter.1 h1).1).1 a b (mem_filter.1 ha).1 (mem_filter.1 hb).1
                (mem_thru.1 (mem_filter.1 h1).1).2 (mem_thru.1 (mem_filter.1 h2).1).2)
            rw [← card_biUnion hdisj]
            have h10 : (K5.powersetCard 2).card = 10 := by rw [card_powersetCard, hK5_5]; decide
            rw [← h10]; refine countVia (K5.powersetCard 2) (Used.biUnion AncK5) (fun e M => M \ L = e) ?_ ?_
            · intro e he; obtain ⟨hsub, hc2⟩ := mem_powersetCard.1 he; obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hc2
              have huK := hsub (mem_insert_self _ _); have hvK := hsub (mem_insert_of_mem (mem_singleton_self _))
              obtain ⟨M, hMHY, hMeq⟩ := hpair_HY u (mem_of_mem_erase huK) v (mem_of_mem_erase hvK) huv
              have hMA : M ∈ Anc F L := by
                rcases hp_cases (mem_filter.1 hMHY).1 with h | hA | hO
                · exact absurd h (mem_filter.1 hMHY).2.1
                · exact hA
                · exfalso
                  have hy0in : y0 ∈ ({u, v} : Finset P) := hMeq ▸ mem_sdiff.2 ⟨hstar M (mem_filter.2 ⟨hO, (mem_filter.1 hMHY).2.2⟩), (mem_sdiff.1 (mem_of_mem_erase hy0)).2⟩
                  rcases mem_insert.1 hy0in with h' | h'; exact ne_of_mem_erase huK h'.symm; exact ne_of_mem_erase hvK (mem_singleton.1 h').symm
              obtain ⟨a, haU, hMa⟩ := hAnc_get M hMA
              exact ⟨M, mem_biUnion.2 ⟨a, haU, mem_filter.2 ⟨hMa, hMeq.symm ▸ hsub⟩⟩, hMeq⟩
            · intro e1 _ e2 _ M _ h1 h2; exact h1.symm.trans h2
          have hup : ∑ a ∈ Used, (AncK5 a).card ≤ 2 * Used.card := by
            calc ∑ a ∈ Used, (AncK5 a).card ≤ ∑ _a ∈ Used, 2 := sum_le_sum hle2
              _ = 2 * Used.card := by rw [sum_const]; change Used.card * 2 = _; omega
          omega
        have hU5 : 5 ≤ Used.card := by
          by_cases hE : OutY = ∅
          · obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < Y.card)
            exact hUsed_ge5_of_vert z hz (by rw [hE]; simp [thru])
          · obtain ⟨E1, hE1⟩ := nonempty_iff_ne_empty.2 hE
            obtain ⟨u1, v1, huv, hE1eq⟩ := card_eq_two.1 (hOutY_two E1 hE1)
            have huY := (mem_filter.1 hE1).2 (hE1eq.symm ▸ mem_insert_self _ _)
            have hvY := (mem_filter.1 hE1).2 (hE1eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
            by_cases hall_u : ∀ M ∈ OutY, u1 ∈ M
            · exact hUsed_ge5_of_star u1 huY hall_u
            by_cases hall_v : ∀ M ∈ OutY, v1 ∈ M
            · exact hUsed_ge5_of_star v1 hvY hall_v
            · push Not at hall_u hall_v
              obtain ⟨E2, hE2, huE2⟩ := hall_u; obtain ⟨E3, hE3, hvE3⟩ := hall_v
              have hvE2 : v1 ∈ E2 := by
                obtain ⟨p, hp1, hp2⟩ := not_disjoint_iff.1 (hm2 E1 hE1 E2 hE2)
                have hp1' : p ∈ ({u1, v1} : Finset P) := hE1eq ▸ mem_sdiff.2 ⟨hp1, disjoint_left.1 (mem_filter.1 (mem_filter.1 hE1).1).2 hp1⟩
                rcases mem_insert.1 hp1' with h | h
                · exact absurd (h ▸ hp2) huE2
                · exact (mem_singleton.1 h) ▸ hp2
              have huE3 : u1 ∈ E3 := by
                obtain ⟨p, hp1, hp3⟩ := not_disjoint_iff.1 (hm2 E1 hE1 E3 hE3)
                have hp1' : p ∈ ({u1, v1} : Finset P) := hE1eq ▸ mem_sdiff.2 ⟨hp1, disjoint_left.1 (mem_filter.1 (mem_filter.1 hE1).1).2 hp1⟩
                rcases mem_insert.1 hp1' with h | h
                · exact h ▸ hp3
                · exact absurd ((mem_singleton.1 h) ▸ hp3) hvE3
              obtain ⟨w1, hw2, hw3⟩ := not_disjoint_iff.1 (hm2 E2 hE2 E3 hE3)
              have hwL := disjoint_left.1 (mem_filter.1 (mem_filter.1 hE2).1).2 hw2
              have hwY := (mem_filter.1 hE2).2 (mem_sdiff.2 ⟨hw2, hwL⟩)
              have hwu : w1 ≠ u1 := fun h => huE2 (h ▸ hw2)
              have hwv : w1 ≠ v1 := fun h => hvE3 (h ▸ hw3)
              have hE2eq : E2 \ L = {v1, w1} := (eq_of_subset_of_card_le (fun z hz => by
                rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hvE2, (mem_sdiff.1 (mem_of_mem_erase hvY)).2⟩
                rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hw2, hwL⟩) (by rw [card_pair hwv.symm, hOutY_two E2 hE2])).symm
              have hE3eq : E3 \ L = {u1, w1} := (eq_of_subset_of_card_le (fun z hz => by
                rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨huE3, (mem_sdiff.1 (mem_of_mem_erase huY)).2⟩
                rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hw3, hwL⟩) (by rw [card_pair hwu.symm, hOutY_two E3 hE3])).symm
              -- Elk punt z ∈ Y \ {u1, v1, w1} (kaart 3) heeft (thru OutY z).card = 0!
              have hZ3 : (Y \ {u1, v1, w1}).card = 3 := by
                rw [card_sdiff_of_subset (fun z hz => by
                  rcases mem_insert.1 hz with rfl | hz; exact huY
                  rcases mem_insert.1 hz with rfl | hz; exact hvY; rw [mem_singleton.1 hz]; exact hwY),
                  hY6, card_insert_of_notMem (by simp [huv, hwu.symm]), card_pair hwv.symm]
              obtain ⟨z, hzZ⟩ := card_pos.1 (by omega : 0 < (Y \ {u1, v1, w1}).card)
              refine hUsed_ge5_of_vert z (mem_sdiff.1 hzZ).1 ?_
              rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro M hM
              obtain ⟨hMO, hzM⟩ := mem_thru.1 hM
              obtain ⟨p1, hp1E, hp1M⟩ := not_disjoint_iff.1 (hm2 E1 hE1 M hMO)
              obtain ⟨p2, hp2E, hp2M⟩ := not_disjoint_iff.1 (hm2 E2 hE2 M hMO)
              obtain ⟨p3, hp3E, hp3M⟩ := not_disjoint_iff.1 (hm2 E3 hE3 M hMO)
              have h1' : p1 ∈ ({u1, v1} : Finset P) := hE1eq ▸ mem_sdiff.2 ⟨hp1E, disjoint_left.1 (mem_filter.1 (mem_filter.1 hE1).1).2 hp1E⟩
              have h2' : p2 ∈ ({v1, w1} : Finset P) := hE2eq ▸ mem_sdiff.2 ⟨hp2E, disjoint_left.1 (mem_filter.1 (mem_filter.1 hE2).1).2 hp2E⟩
              have h3' : p3 ∈ ({u1, w1} : Finset P) := hE3eq ▸ mem_sdiff.2 ⟨hp3E, disjoint_left.1 (mem_filter.1 (mem_filter.1 hE3).1).2 hp3E⟩
              have hznot3 : z ∉ ({u1, v1, w1} : Finset P) := (mem_sdiff.1 hzZ).2
              have hM2 := hOutY_two M hMO
              have hcon : ∀ a b : P, a ∈ ({u1, v1, w1} : Finset P) → b ∈ ({u1, v1, w1} : Finset P) → a ≠ b → a ∈ M → b ∈ M → False := fun a b ha hb hab haM hbM => by
                have hza : z ≠ a := fun h => hznot3 (h ▸ ha); have hzb : z ≠ b := fun h => hznot3 (h ▸ hb)
                have h3 : ({z, a, b} : Finset P) ⊆ M \ L := fun x hx => by
                  rcases mem_insert.1 hx with rfl | hx; exact mem_sdiff.2 ⟨hzM, disjoint_left.1 (mem_filter.1 (mem_filter.1 hMO).1).2 hzM⟩
                  rcases mem_insert.1 hx with rfl | hx; exact mem_sdiff.2 ⟨haM, disjoint_left.1 (mem_filter.1 (mem_filter.1 hMO).1).2 haM⟩
                  rw [mem_singleton.1 hx]; exact mem_sdiff.2 ⟨hbM, disjoint_left.1 (mem_filter.1 (mem_filter.1 hMO).1).2 hbM⟩
                have hc3 : ({z, a, b} : Finset P).card = 3 := by rw [card_insert_of_notMem (by simp [hza, hzb]), card_pair hab]
                have := hc3 ▸ card_le_card h3; omega
              rcases mem_insert.1 h1' with h1e | h1'
              · rcases mem_insert.1 h2' with h2e | h2'
                · exact hcon u1 v1 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) huv (h1e ▸ hp1M) (h2e ▸ hp2M)
                · exact hcon u1 w1 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hwu.symm (h1e ▸ hp1M) ((mem_singleton.1 h2') ▸ hp2M)
              · rcases mem_insert.1 h3' with h3e | h3'
                · exact hcon u1 v1 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) huv (h3e ▸ hp3M) ((mem_singleton.1 h1') ▸ hp1M)
                · exact hcon v1 w1 (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hwv.symm
                    ((mem_singleton.1 h1') ▸ hp1M) ((mem_singleton.1 h3') ▸ hp3M)
        omega
      exact k6_onefact_colorable g hL h6 hS6eq hu1 hD6all (fun M1 h1 M2 h2 h1s h2s => hm2 M1 (mem_filter.2 ⟨h1, h1s⟩) M2 (mem_filter.2 ⟨h2, h2s⟩))

end EFL13Rank6

