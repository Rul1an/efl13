module
public import EFL13.R6.K0Match
@[expose] public section

/-!
# c0: volledige sluiting vanuit de meetkundige hypothesen (zonder enumeratiehypothese)

Antigravity — Gemini 4 Neon (Extra High), 6 december 2026. Privé.
Opdracht: `paper-dossier/OPDRACHT-RANG6-LOKAAL.md` (onderdeel Antigravity) en
`claude-r6-c6c7-brug/REGISTER.md`.

We sluiten de volledige rang-6-censuscategorie `c0` (`K F L = 0 ∧ u F L = 0`, alle
2.038.396.630 configuraties inclusief K₇, en in feite elke lineaire ruimte op 13 punten met
een 6-lijn `L` die aan `K = 0 ∧ u = 0` voldoet, zonder `37 ≤ F.card ≤ 54` nodig te hebben)
rechtstreeks in de Lean-kernel:

1. `pi_card_le_four_of_u0`: uit `u F L = 0` (voor elk `K`, dus zeker in `c0`) volgt
   `(Pi F L).card ≤ 4` en `∀ x ∈ Pi F L, 4 ≤ o F L x`.
2. `exists_out_matching_cover_le4` (`K0Match.lean`): een buitenmatching `M0 ⊆ Out F L` dekt `Pi F L`.
3. `heavy_of_zero_budget` (`K0Heavy.lean`): met `fixed = insert L M0`, `f = fun _ => 0` en
   `Unused F L = ∅` geldt de zware-lijnvoorwaarde van `LL.rule6h` onvoorwaardelijk (`|H0| ≤ 10 < 12`).
4. `c0_colorable`: samenvoeging via `LL.rule6h` geeft `EFL13Completion.Colorable F`.

Tevens definiëren we `C1` (`K F L = 0 ∧ 0 < u F L`) en bewijzen we de gemeenschappelijke
`K = 0`-eigenschappen (`pi_o_ge_five_of_ge_five`) voor vervolgwerk aan `c1`.
-/

namespace EFL13K0Census
open Finset LL EFL13C9Census

section Defs
variable (F : Finset Line) (L : Line)

/-- De censuscategorie c0 (`cat[0]`): kopievraag `K = 0` en alle zes ankers gebruikt (`u = 0`). -/
def C0 : Prop :=
  K F L = 0 ∧ u F L = 0

/-- De censuscategorie c1 (`cat[1]`): kopievraag `K = 0` met minstens één ongebruikt anker (`u ≥ 1`). -/
def C1 : Prop :=
  K F L = 0 ∧ 0 < u F L

end Defs

section Proofs
variable {F : Finset Line} {L : Line}

/-- `K F L = 0` betekent dat elk paar in `demand F L` hoogstens vraag 1 heeft (`need ≤ 1`). -/
theorem need_le_one_of_K_eq_zero (hK : K F L = 0) {a x : P} (he : (a, x) ∈ demand F L) :
    need F L a x ≤ 1 := by
  have hnonneg : ∀ e ∈ demand F L, (0 : ℤ) ≤ max 0 (need F L e.1 e.2 - 1) :=
    fun _ _ => le_max_left _ _
  have hall := (sum_eq_zero_iff_of_nonneg hnonneg).1 hK
  have h0 : max (0 : ℤ) (need F L a x - 1) = 0 := hall (a, x) he
  have hle : need F L a x - 1 ≤ 0 := le_trans (le_max_right _ _) (le_of_eq h0)
  omega

/-- Een kruispaarlijn `{a, x} ∈ F` (`a ∈ L`, `x ∉ L`) wordt niet door een verankerde lijn gedekt. -/
theorem not_covered_of_pair (g : Space F) {a x : P} (ha : a ∈ L) (hx : x ∉ L)
    (hp : ({a, x} : Line) ∈ F) : ¬ covered F L a x := by
  rintro ⟨N, hNA, haN, hxN⟩
  have hNF : N ∈ F := (mem_filter.1 hNA).1
  have hge2 : 2 ≤ (N \ L).card := (mem_filter.1 hNA).2.2.2
  have hax : a ≠ x := fun e => hx (e ▸ ha)
  have hEq : N = {a, x} := g.eq hNF hp hax haN hxN (mem_insert_self _ _)
    (mem_insert_of_mem (mem_singleton_self _))
  have hsub : ({a, x} : Line) \ L ⊆ {x} := by
    intro z hz
    obtain ⟨hzax, hzL⟩ := mem_sdiff.1 hz
    rcases mem_insert.1 hzax with rfl | hzax
    · exact absurd ha hzL
    · exact hzax
  have hc := card_le_card hsub
  rw [hEq] at hge2
  simp at hc
  omega

/-- Elk punt in `Pi F L` heeft buitengraad minstens 4. -/
theorem pi_o_ge_four (g : Space F) (h6 : L.card = 6) {x : P} (hx : x ∈ Pi F L) :
    4 ≤ o F L x := by
  obtain ⟨-, a, haL, -, hneed⟩ := mem_filter.1 hx
  have hr3 := r_le_three g h6 haL
  unfold need at hneed
  omega

/-- De ankers die `y ∉ L` via een verankerde lijn dekken zijn injectief verbonden met
`thru (Anc F L) y`. -/
theorem covered_anchors_le_anc_deg (g : Space F) (hL : L ∈ F) {A : Finset P} (hAL : A ⊆ L)
    {y : P} :
    (A.filter (fun a => covered F L a y)).card ≤ (thru (Anc F L) y).card := by
  apply countVia _ _ (fun a N => a ∈ N)
  · intro a ha
    obtain ⟨-, N, hNA, haN, hyN⟩ := mem_filter.1 ha
    exact ⟨N, mem_thru.2 ⟨hNA, hyN⟩, haN⟩
  · intro a ha b hb N hN haN hbN
    have hNA := (mem_thru.1 hN).1
    have hm := meet_le g hL (mem_filter.1 hNA).1 (mem_filter.1 hNA).2.1
    exact card_le_one.1 hm a (mem_inter.2 ⟨haN, hAL (mem_filter.1 ha).1⟩)
      b (mem_inter.2 ⟨hbN, hAL (mem_filter.1 hb).1⟩)

/-- Een anker `a ∈ L` met `r F L a = 3` dat `x0 ∉ L` niet dekt, dekt alle overige 6 buitenpunten. -/
theorem r3_covers_erase (g : Space F) (h6 : L.card = 6) {a x0 : P} (ha : a ∈ L)
    (hr3 : r F L a = 3) (hx0 : x0 ∉ L) (hnc : ¬ covered F L a x0) :
    ∀ y ∈ univ \ L, y ≠ x0 → covered F L a y := by
  set T := thru (Anc F L) a
  have hpd : (T : Set Line).PairwiseDisjoint (fun N => N \ L) := by
    intro M hM N hN ne
    rw [Function.onFun, disjoint_left]
    intro y hyM hyN
    have hay : a ≠ y := fun e => (mem_sdiff.1 hyM).2 (e ▸ ha)
    exact ne (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1 hay
      (mem_thru.1 hM).2 (mem_sdiff.1 hyM).1 (mem_thru.1 hN).2 (mem_sdiff.1 hyN).1)
  have hsub : T.biUnion (fun N => N \ L) ⊆ (univ \ L).erase x0 := by
    intro y hy
    obtain ⟨N, hNT, hyN⟩ := mem_biUnion.1 hy
    have hyL : y ∉ L := (mem_sdiff.1 hyN).2
    have hcov : covered F L a y := ⟨N, (mem_thru.1 hNT).1, (mem_thru.1 hNT).2, (mem_sdiff.1 hyN).1⟩
    exact mem_erase.2 ⟨fun e => hnc (e ▸ hcov), mem_sdiff.2 ⟨mem_univ _, hyL⟩⟩
  have hlow : T.card * 2 ≤ ∑ N ∈ T, (N \ L).card :=
    card_nsmul_le_sum T (fun N => (N \ L).card) 2
      (fun N hN => (mem_filter.1 (mem_thru.1 hN).1).2.2.2)
  have heq : T.biUnion (fun N => N \ L) = (univ \ L).erase x0 := by
    apply eq_of_subset_of_card_le hsub
    rw [card_biUnion hpd, card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hx0⟩),
      card_outside_seven h6]
    have hT3 : T.card = 3 := hr3
    omega
  intro y hyX hyx0
  have hy_in : y ∈ T.biUnion (fun N => N \ L) := by
    rw [heq]; exact mem_erase.2 ⟨hyx0, hyX⟩
  obtain ⟨N, hNT, hyN⟩ := mem_biUnion.1 hy_in
  exact ⟨N, (mem_thru.1 hNT).1, (mem_thru.1 hNT).2, (mem_sdiff.1 hyN).1⟩

/-- Stap A (geldt voor elke ruimte met `|Pi| ≥ 5`, zelfs zonder `K = 0` of `u = 0`!):
als `(Pi F L).card ≥ 5`, dan heeft elk punt van `Pi F L` buitengraad minstens 5. -/
theorem pi_o_ge_five_of_ge_five (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (h5 : 5 ≤ (Pi F L).card) : ∀ x ∈ Pi F L, 5 ≤ o F L x := by
  classical
  have hseven := card_outside_seven h6
  by_contra hcon
  push Not at hcon
  obtain ⟨x0, hx0Pi, hlt5⟩ := hcon
  have hx0X : x0 ∈ univ \ L := (mem_filter.1 hx0Pi).1
  have hx0L : x0 ∉ L := (mem_sdiff.1 hx0X).2
  have ho0 : o F L x0 = 4 := by
    have := pi_o_ge_four g h6 hx0Pi; omega
  obtain ⟨-, a0, ha0L, hdem0, hneed0⟩ := mem_filter.1 hx0Pi
  have hnc0 : ¬ covered F L a0 x0 := (mem_filter.1 hdem0).2.2
  have hr0 : r F L a0 = 3 := by
    have := r_le_three g h6 ha0L
    unfold need at hneed0
    omega
  have hcov0 : ∀ y ∈ univ \ L, y ≠ x0 → covered F L a0 y :=
    r3_covers_erase g h6 ha0L hr0 hx0L hnc0
  by_cases hex1 : ∃ x1 ∈ (Pi F L).erase x0, o F L x1 = 4
  · obtain ⟨x1, hx1e, ho1⟩ := hex1
    have hx10 : x1 ≠ x0 := ne_of_mem_erase hx1e
    have hx1Pi : x1 ∈ Pi F L := mem_of_mem_erase hx1e
    have hx1X : x1 ∈ univ \ L := (mem_filter.1 hx1Pi).1
    have hx1L : x1 ∉ L := (mem_sdiff.1 hx1X).2
    obtain ⟨-, a1, ha1L, hdem1, hneed1⟩ := mem_filter.1 hx1Pi
    have hnc1 : ¬ covered F L a1 x1 := (mem_filter.1 hdem1).2.2
    have hr1 : r F L a1 = 3 := by
      have := r_le_three g h6 ha1L
      unfold need at hneed1
      omega
    have ha10 : a1 ≠ a0 := fun e => hnc1 (e ▸ hcov0 x1 hx1X hx10)
    have hcov1 : ∀ y ∈ univ \ L, y ≠ x1 → covered F L a1 y :=
      r3_covers_erase g h6 ha1L hr1 hx1L hnc1
    have hcard2 : 3 ≤ (((Pi F L).erase x0).erase x1).card := by
      rw [card_erase_of_mem hx1e, card_erase_of_mem hx0Pi]; omega
    obtain ⟨x2, hx2e⟩ := card_pos.1 (by omega : 0 < (((Pi F L).erase x0).erase x1).card)
    have hx21 : x2 ≠ x1 := ne_of_mem_erase hx2e
    have hx20 : x2 ≠ x0 := ne_of_mem_erase (mem_of_mem_erase hx2e)
    have hx2Pi : x2 ∈ Pi F L := mem_of_mem_erase (mem_of_mem_erase hx2e)
    have hx2X : x2 ∈ univ \ L := (mem_filter.1 hx2Pi).1
    have hx2L : x2 ∉ L := (mem_sdiff.1 hx2X).2
    have hanc2 : 2 ≤ (thru (Anc F L) x2).card := by
      have hsub : ({a0, a1} : Finset P) ⊆ L.filter (fun a => covered F L a x2) := by
        intro a ha
        rcases mem_insert.1 ha with rfl | ha
        · exact mem_filter.2 ⟨ha0L, hcov0 x2 hx2X hx20⟩
        · rw [mem_singleton.1 ha]; exact mem_filter.2 ⟨ha1L, hcov1 x2 hx2X hx21⟩
      have hc := (card_le_card hsub).trans (covered_anchors_le_anc_deg g hL (Subset.refl L))
      rwa [card_pair ha10.symm] at hc
    have ho2 : o F L x2 = 4 := by
      have hb := outside_budget g hx2L
      have hge := pi_o_ge_four g h6 hx2Pi
      omega
    obtain ⟨-, a2, ha2L, hdem2, hneed2⟩ := mem_filter.1 hx2Pi
    have hnc2 : ¬ covered F L a2 x2 := (mem_filter.1 hdem2).2.2
    have hr2 : r F L a2 = 3 := by
      have := r_le_three g h6 ha2L
      unfold need at hneed2
      omega
    have ha20 : a2 ≠ a0 := fun e => hnc2 (e ▸ hcov0 x2 hx2X hx20)
    have ha21 : a2 ≠ a1 := fun e => hnc2 (e ▸ hcov1 x2 hx2X hx21)
    have hcov2 : ∀ y ∈ univ \ L, y ≠ x2 → covered F L a2 y :=
      r3_covers_erase g h6 ha2L hr2 hx2L hnc2
    have hcard3 : 2 ≤ ((((Pi F L).erase x0).erase x1).erase x2).card := by
      rw [card_erase_of_mem hx2e]; omega
    obtain ⟨x3, hx3e⟩ := card_pos.1
      (by omega : 0 < ((((Pi F L).erase x0).erase x1).erase x2).card)
    have hx32 : x3 ≠ x2 := ne_of_mem_erase hx3e
    have hx31 : x3 ≠ x1 := ne_of_mem_erase (mem_of_mem_erase hx3e)
    have hx30 : x3 ≠ x0 := ne_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx3e))
    have hx3Pi : x3 ∈ Pi F L := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx3e))
    have hx3X : x3 ∈ univ \ L := (mem_filter.1 hx3Pi).1
    have hx3L : x3 ∉ L := (mem_sdiff.1 hx3X).2
    have hanc3 : 3 ≤ (thru (Anc F L) x3).card := by
      have hsub : ({a0, a1, a2} : Finset P) ⊆ L.filter (fun a => covered F L a x3) := by
        intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact mem_filter.2 ⟨ha0L, hcov0 x3 hx3X hx30⟩
        · exact mem_filter.2 ⟨ha1L, hcov1 x3 hx3X hx31⟩
        · exact mem_filter.2 ⟨ha2L, hcov2 x3 hx3X hx32⟩
      have hcard_a : ({a0, a1, a2} : Finset P).card = 3 := by
        rw [card_insert_of_notMem, card_pair ha21.symm]
        simp [ha10.symm, ha20.symm]
      have hc := (card_le_card hsub).trans (covered_anchors_le_anc_deg g hL (Subset.refl L))
      rwa [hcard_a] at hc
    have hb := outside_budget g hx3L
    have hge := pi_o_ge_four g h6 hx3Pi
    omega
  · push Not at hex1
    set S := (Pi F L).erase x0
    have hS4 : 4 ≤ S.card := by rw [card_erase_of_mem hx0Pi]; omega
    have hS_sub : S ⊆ univ \ L := fun y hy => (mem_filter.1 (mem_of_mem_erase hy)).1
    have hS_o5 : ∀ y ∈ S, o F L y = 5 := by
      intro y hy
      have hyPi := mem_of_mem_erase hy
      have hyX := (mem_filter.1 hyPi).1
      have hyL := (mem_sdiff.1 hyX).2
      have hge4 := pi_o_ge_four g h6 hyPi
      have hne4 := hex1 y hy
      have h1 : 1 ≤ (thru (Anc F L) y).card := by
        have hsub : ({a0} : Finset P) ⊆ L.filter (fun a => covered F L a y) :=
          singleton_subset_iff.2 (mem_filter.2 ⟨ha0L, hcov0 y hyX (ne_of_mem_erase hy)⟩)
        have hc := (card_le_card hsub).trans (covered_anchors_le_anc_deg g hL (Subset.refl L))
        simpa using hc
      have hb := outside_budget g hyL
      omega
    have hS_no_other : ∀ y ∈ S, ∀ a ∈ L, a ≠ a0 → ¬ covered F L a y := by
      intro y hy a haL ha0 hcov
      have hyPi := mem_of_mem_erase hy
      have hyX := (mem_filter.1 hyPi).1
      have hyL := (mem_sdiff.1 hyX).2
      have hsub : ({a0, a} : Finset P) ⊆ L.filter (fun b => covered F L b y) := by
        intro b hb
        rcases mem_insert.1 hb with rfl | hb
        · exact mem_filter.2 ⟨ha0L, hcov0 y hyX (ne_of_mem_erase hy)⟩
        · rw [mem_singleton.1 hb]; exact mem_filter.2 ⟨haL, hcov⟩
      have hc := (card_le_card hsub).trans (covered_anchors_le_anc_deg g hL (Subset.refl L))
      rw [card_pair ha0.symm] at hc
      have hb := outside_budget g hyL
      have ho5 := hS_o5 y hy
      omega
    obtain ⟨y0, hy0S⟩ := card_pos.1 (by omega : 0 < S.card)
    have hy0Pi := mem_of_mem_erase hy0S
    obtain ⟨-, a1, ha1L, hdem1, hneed1⟩ := mem_filter.1 hy0Pi
    have hnc1 : ¬ covered F L a1 y0 := (mem_filter.1 hdem1).2.2
    have ha10 : a1 ≠ a0 := fun e => hnc1 (e ▸ hcov0 y0 (hS_sub hy0S) (ne_of_mem_erase hy0S))
    have hr1 : 2 ≤ r F L a1 := by
      have ho5 := hS_o5 y0 hy0S
      unfold need at hneed1
      omega
    set T1 := thru (Anc F L) a1
    have hpd : (T1 : Set Line).PairwiseDisjoint (fun N => N \ L) := by
      intro M hM N hN ne
      rw [Function.onFun, disjoint_left]
      intro z hzM hzN
      have haz : a1 ≠ z := fun e => (mem_sdiff.1 hzM).2 (e ▸ ha1L)
      exact ne (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1 haz
        (mem_thru.1 hM).2 (mem_sdiff.1 hzM).1 (mem_thru.1 hN).2 (mem_sdiff.1 hzN).1)
    have hbi : T1.biUnion (fun N => N \ L) ⊆ (univ \ L) \ S := by
      intro z hz
      obtain ⟨N, hNT, hzN⟩ := mem_biUnion.1 hz
      refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hzN).2⟩, fun hzS => ?_⟩
      exact hS_no_other z hzS a1 ha1L ha10 ⟨N, (mem_thru.1 hNT).1, (mem_thru.1 hNT).2,
        (mem_sdiff.1 hzN).1⟩
    have hlow : T1.card * 2 ≤ ∑ N ∈ T1, (N \ L).card :=
      card_nsmul_le_sum T1 (fun N => (N \ L).card) 2
        (fun N hN => (mem_filter.1 (mem_thru.1 hN).1).2.2.2)
    have hup := card_le_card hbi
    rw [card_biUnion hpd, card_sdiff_of_subset hS_sub, hseven] at hup
    have hT1_ge : 2 ≤ T1.card := hr1
    omega

/-- De totale hoeveelheid verankerde lijnen is de som van `r F L a` over `a ∈ L`. -/
theorem anc_card_eq_sum_r (g : Space F) (hL : L ∈ F) :
    (Anc F L).card = ∑ a ∈ L, r F L a := by
  have hbi : L.biUnion (fun a => thru (Anc F L) a) = Anc F L := by
    ext N
    rw [mem_biUnion]
    constructor
    · rintro ⟨a, -, hN⟩; exact (mem_thru.1 hN).1
    · intro hN
      obtain ⟨a, haN, haL⟩ := not_disjoint_iff.1 (mem_filter.1 hN).2.2.1
      exact ⟨a, haL, mem_thru.2 ⟨hN, haN⟩⟩
  have hpd : (L : Set P).PairwiseDisjoint (fun a => thru (Anc F L) a) := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro N hNa hNb
    have hNA := (mem_thru.1 hNa).1
    have hm := meet_le g hL (mem_filter.1 hNA).1 (mem_filter.1 hNA).2.1
    exact hab (card_le_one.1 hm a (mem_inter.2 ⟨(mem_thru.1 hNa).2, ha⟩)
      b (mem_inter.2 ⟨(mem_thru.1 hNb).2, hb⟩))
  rw [← hbi, card_biUnion hpd]
  rfl

/-- Stap B (`u = 0`-begrenzing): bij `u F L = 0` zijn er hoogstens 4 punten in `Pi F L`
(geldt voor elk `K`, dus in het bijzonder voor heel `c0`). -/
theorem pi_card_le_four_of_u0 (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hu : u F L = 0) : (Pi F L).card ≤ 4 := by
  classical
  have hseven := card_outside_seven h6
  by_contra h5'
  have h5 : 5 ≤ (Pi F L).card := by omega
  have hPi_sub : Pi F L ⊆ univ \ L := filter_subset _ _
  have hPi_le7 : (Pi F L).card ≤ 7 := by
    have := card_le_card hPi_sub; omega
  have ho5 : ∀ x ∈ Pi F L, 5 ≤ o F L x := pi_o_ge_five_of_ge_five g hL h6 h5
  have hanc_le1 : ∀ x ∈ Pi F L, (thru (Anc F L) x).card ≤ 1 := by
    intro x hx
    have hxL : x ∉ L := (mem_sdiff.1 (hPi_sub hx)).2
    have hb := outside_budget g hxL
    have := ho5 x hx
    omega
  have hr_pos : ∀ a ∈ L, 1 ≤ r F L a := by
    intro a haL
    by_contra h0
    have haU : a ∈ Unused F L := mem_filter.2 ⟨haL, by omega⟩
    rw [unused_eq_empty_of_u0 h6 hu] at haU
    exact notMem_empty _ haU
  -- Hulplemma: er is hoogstens één verankerde lijn binnen een 2-puntsrest `R ⊆ univ \ L`.
  have hle1_in_le2 : ∀ (A : Finset Line) (R : Finset P), A ⊆ Anc F L → R.card ≤ 2 →
      (∀ N ∈ A, N \ L ⊆ R) → A.card ≤ 1 := by
    intro A R hAA hR2 hsub
    rw [card_le_one]
    intro M hM N hN
    have hM2 : 2 ≤ (M \ L).card := (mem_filter.1 (hAA hM)).2.2.2
    have hN2 : 2 ≤ (N \ L).card := (mem_filter.1 (hAA hN)).2.2.2
    have hMR : M \ L = R := eq_of_subset_of_card_le (hsub M hM) (by omega)
    have hNR : N \ L = R := eq_of_subset_of_card_le (hsub N hN) (by omega)
    have hR_eq2 : R.card = 2 := by have := card_le_card (hsub M hM); omega
    obtain ⟨p, q, hpq, hRpq⟩ := card_eq_two.1 hR_eq2
    have hpM : p ∈ M := (mem_sdiff.1 (hMR.symm ▸ hRpq ▸ mem_insert_self p {q})).1
    have hqM : q ∈ M := (mem_sdiff.1 (hMR.symm ▸ hRpq ▸ mem_insert_of_mem (mem_singleton_self q))).1
    have hpN : p ∈ N := (mem_sdiff.1 (hNR.symm ▸ hRpq ▸ mem_insert_self p {q})).1
    have hqN : q ∈ N := (mem_sdiff.1 (hNR.symm ▸ hRpq ▸ mem_insert_of_mem (mem_singleton_self q))).1
    exact g.eq (mem_filter.1 (hAA hM)).1 (mem_filter.1 (hAA hN)).1 hpq hpM hqM hpN hqN
  -- Bewijs dat |Anc F L| ≥ 7 (uit u = 0 en |Pi| ≥ 5).
  have hAnc7 : 7 ≤ (Anc F L).card := by
    by_cases hex2 : ∃ a0 ∈ L, 2 ≤ r F L a0
    · obtain ⟨a0, ha0L, hr2⟩ := hex2
      rw [anc_card_eq_sum_r g hL, ← add_sum_erase _ _ ha0L]
      have hrest : (L.erase a0).card * 1 ≤ ∑ a ∈ L.erase a0, r F L a :=
        card_nsmul_le_sum (L.erase a0) (r F L) 1 (fun a ha => hr_pos a (mem_of_mem_erase ha))
      rw [card_erase_of_mem ha0L, h6] at hrest
      omega
    · push Not at hex2
      have hAnc6 : (Anc F L).card = 6 := by
        rw [anc_card_eq_sum_r g hL]
        have h1 : ∀ a ∈ L, r F L a = 1 := fun a ha => by
          have := hr_pos a ha; have := hex2 a ha; omega
        rw [sum_congr rfl h1, sum_const, h6]; simp
      have hno_hit : ∀ N ∈ Anc F L, N \ L ⊆ (univ \ L) \ Pi F L := by
        intro N hNA z hz
        refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩, fun hzPi => ?_⟩
        obtain ⟨-, a, haL, -, hneed⟩ := mem_filter.1 hzPi
        have hra1 : r F L a ≤ 1 := by have := hex2 a haL; omega
        have ho6 : 6 ≤ o F L z := by unfold need at hneed; omega
        have hpos : 1 ≤ (thru (Anc F L) z).card :=
          card_pos.2 ⟨N, mem_thru.2 ⟨hNA, (mem_sdiff.1 hz).1⟩⟩
        have hb := outside_budget g (mem_sdiff.1 hz).2
        omega
      have hR2 : ((univ \ L) \ Pi F L).card ≤ 2 := by
        rw [card_sdiff_of_subset hPi_sub, hseven]; omega
      have hle1 := hle1_in_le2 (Anc F L) ((univ \ L) \ Pi F L) (Subset.refl _) hR2 hno_hit
      omega
  -- Splits Anc F L in lijnen die Pi raken en lijnen disjunct van Pi.
  set Ahit := (Anc F L).filter (fun N => ¬ Disjoint N (Pi F L))
  set Amiss := (Anc F L).filter (fun N => Disjoint N (Pi F L))
  have hsp : Amiss.card + Ahit.card = (Anc F L).card :=
    card_filter_add_card_filter_not (s := Anc F L) (fun N => Disjoint N (Pi F L))
  -- Dubbele telling op incidenties tussen Ahit en Pi:
  have hdc : ∑ N ∈ Ahit, (N ∩ Pi F L).card = ∑ x ∈ Pi F L, (thru Ahit x).card := by
    have h1 : ∀ N ∈ Ahit, (N ∩ Pi F L).card = ∑ x ∈ Pi F L, if x ∈ N then 1 else 0 := by
      intro N _
      rw [← card_filter]
      congr 1
      ext x
      simp [and_comm]
    have h2 : ∀ x ∈ Pi F L, (thru Ahit x).card = ∑ N ∈ Ahit, if x ∈ N then 1 else 0 := by
      intro x _
      rw [thru, card_filter]
    rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
  have hinc_le : ∑ N ∈ Ahit, (N ∩ Pi F L).card ≤ (Pi F L).card := by
    rw [hdc]
    have h := sum_le_card_nsmul (Pi F L) (fun x => (thru Ahit x).card) 1 (fun x hx => by
      have hsub : thru Ahit x ⊆ thru (Anc F L) x :=
        filter_subset_filter _ (filter_subset _ _)
      exact (card_le_card hsub).trans (hanc_le1 x hx))
    simpa using h
  have hAhit_le : Ahit.card ≤ (Pi F L).card := by
    have hlow : Ahit.card * 1 ≤ ∑ N ∈ Ahit, (N ∩ Pi F L).card :=
      card_nsmul_le_sum Ahit (fun N => (N ∩ Pi F L).card) 1 (fun N hN => by
        obtain ⟨x, hxN, hxPi⟩ := not_disjoint_iff.1 (mem_filter.1 hN).2
        exact card_pos.2 ⟨x, mem_inter.2 ⟨hxN, hxPi⟩⟩)
    omega
  -- Gevalsplitsing op |Pi| ∈ {5, 6, 7}:
  have hAmiss_sub : ∀ N ∈ Amiss, N \ L ⊆ (univ \ L) \ Pi F L := by
    intro N hN z hz
    refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩, fun hzPi => ?_⟩
    exact disjoint_left.1 (mem_filter.1 hN).2 (mem_sdiff.1 hz).1 hzPi
  by_cases hPi5 : (Pi F L).card = 5
  · have hR2 : ((univ \ L) \ Pi F L).card ≤ 2 := by
      rw [card_sdiff_of_subset hPi_sub, hseven, hPi5]
    have hAm1 := hle1_in_le2 Amiss ((univ \ L) \ Pi F L) (filter_subset _ _) hR2 hAmiss_sub
    omega
  · have hAm0 : Amiss.card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro N hN
      have hN2 : 2 ≤ (N \ L).card := (mem_filter.1 (mem_filter.1 hN).1).2.2.2
      have hc := card_le_card (hAmiss_sub N hN)
      rw [card_sdiff_of_subset hPi_sub, hseven] at hc
      omega
    by_cases hPi6 : (Pi F L).card = 6
    · omega
    · have hPi7 : (Pi F L).card = 7 := by omega
      have hPi_eq : Pi F L = univ \ L :=
        eq_of_subset_of_card_le hPi_sub (by rw [hseven, hPi7])
      have hlow2 : Ahit.card * 2 ≤ ∑ N ∈ Ahit, (N ∩ Pi F L).card :=
        card_nsmul_le_sum Ahit (fun N => (N ∩ Pi F L).card) 2 (fun N hN => by
          have hNA := (mem_filter.1 hN).1
          have h2 : 2 ≤ (N \ L).card := (mem_filter.1 hNA).2.2.2
          have heq : N ∩ Pi F L = N \ L := by
            rw [hPi_eq]; ext z; simp
          rw [heq]; exact h2)
      omega

/-- **Hoofdstelling (sluiting van heel c0).**
Elke lineaire ruimte `F` op dertien punten met een 6-lijn `L ∈ F` waarvoor `C0 F L`
(`K F L = 0 ∧ u F L = 0`) geldt, is 13-kleurbaar. Geen enumeratiehypothese, geen
lijnaantalbeperking `37 ≤ m ≤ 54`, uitsluitend de standaard Lean-axioma's. -/
theorem c0_colorable (g : Space F) (hL : L ∈ F) (h6 : L.card = 6) (hc : C0 F L) :
    EFL13Completion.Colorable F := by
  classical
  have hseven : (univ \ L).card = 7 := card_outside_seven h6
  have hUn : Unused F L = ∅ := unused_eq_empty_of_u0 h6 hc.2
  have hPi_sub : Pi F L ⊆ univ \ L := filter_subset _ _
  have hPi4 : (Pi F L).card ≤ 4 := pi_card_le_four_of_u0 g hL h6 hc.2
  have hPio : ∀ x ∈ Pi F L, 4 ≤ o F L x := fun x hx => pi_o_ge_four g h6 hx
  obtain ⟨M0, hM0_out, hM0_match, hM0_cov⟩ :=
    exists_out_matching_cover_le4 g h6 (Pi F L) hPi_sub hPi4 hPio
  let fixed : Finset Line := insert L M0
  let f : Line → Fin 13 := fun _ => 0
  have hLfix : L ∈ fixed := mem_insert_self L M0
  have hfprop : ∀ M ∈ fixed, ∀ N ∈ fixed, Conf M N → f M ≠ f N := by
    intro M hM N hN hconf
    exfalso
    rcases mem_insert.1 hM with rfl | hM' <;> rcases mem_insert.1 hN with rfl | hN'
    · exact hconf.1 rfl
    · exact hconf.2 (mem_filter.1 (hM0_out hN')).2.symm
    · exact hconf.2 (mem_filter.1 (hM0_out hM')).2
    · exact hconf.2 (hM0_match M hM' N hN' hconf.1)
  have hC1 : ∀ a ∈ L, 1 ≤ r F L a → ∀ x ∉ L, ({a, x} : Line) ∈ F →
      r F L a + o F L x ≤ 6 + (colsF F L fixed f a ∩ colsF F L fixed f x).card := by
    intro a haL hr1 x hxL hpair
    have hnc : ¬ covered F L a x := not_covered_of_pair g haL hxL hpair
    have hdem : (a, x) ∈ demand F L :=
      mem_filter.2 ⟨mem_product.2 ⟨haL, mem_sdiff.2 ⟨mem_univ _, hxL⟩⟩, hr1, hnc⟩
    have hneed_le : need F L a x ≤ 1 := need_le_one_of_K_eq_zero hc.1 hdem
    by_cases hle6 : r F L a + o F L x ≤ 6
    · omega
    · have hneed1 : 1 ≤ need F L a x := by unfold need; omega
      have hxPi : x ∈ Pi F L :=
        mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hxL⟩, a, haL, hdem, hneed1⟩
      obtain ⟨M, hM0, hxM⟩ := hM0_cov x hxPi
      have hMout : M ∈ Out F L := hM0_out hM0
      have hMHp : M ∈ Hp F L := by
        obtain ⟨hMF, hMdisj⟩ := mem_filter.1 hMout
        have hsz := g.size M hMF
        exact mem_filter.2 ⟨hMF, Or.inr (by rw [sdiff_eq_self_of_disjoint hMdisj]; exact hsz)⟩
      have hLHp : L ∈ Hp F L := mem_filter.2 ⟨hL, Or.inl rfl⟩
      have h0a : (0 : Fin 13) ∈ colsF F L fixed f a :=
        mem_image.2 ⟨L, mem_filter.2 ⟨mem_thru.2 ⟨hLHp, haL⟩, hLfix⟩, rfl⟩
      have h0x : (0 : Fin 13) ∈ colsF F L fixed f x :=
        mem_image.2 ⟨M, mem_filter.2 ⟨mem_thru.2 ⟨hMHp, hxM⟩, mem_insert_of_mem hM0⟩, rfl⟩
      have h1 : 1 ≤ (colsF F L fixed f a ∩ colsF F L fixed f x).card :=
        card_pos.2 ⟨0, mem_inter.2 ⟨h0a, h0x⟩⟩
      unfold need at hneed_le
      omega
  exact rule6h g hL hseven fixed f hLfix rfl hfprop 1 (by decide) id
    (fun a ha => by rw [hUn] at ha; exact (notMem_empty _ ha).elim)
    (fun a ha => by rw [hUn] at ha; exact (notMem_empty _ ha).elim)
    (fun a ha => by rw [hUn] at ha; exact (notMem_empty _ ha).elim)
    (fun a ha => by rw [hUn] at ha; exact (notMem_empty _ ha).elim)
    (fun hne => by rw [hUn] at hne; exact (not_nonempty_empty hne).elim)
    hC1
    (heavy_of_zero_budget g hL h6 hc.2 hLfix id 1)

end Proofs


end EFL13K0Census
