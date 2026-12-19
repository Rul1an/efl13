module
public import EFL13.Rank5Local.A5
@[expose] public section

/-!
# Uniform `Degen` uit de meetkunde van Deel I (Lemma 1.2), en de A4-tak Pr = ∅ zonder open hypothese (Claude, privé)

Fasen: `fase M = 2` als M een punt van H67 bevat, `1` als M minstens 3 punten buiten L heeft, anders `0`.
Kies in S een lijn M van minimale fase. Haar buren in S hebben fase ≥ fase M en worden per punt van M geteld:
* fase 0 (2-lijn zonder w): (d x − 1) + (d y − 1) + (r a − 1) ≤ 4 + 4 + 3 = 11;
* fase 1 (lange lijn zonder w): per buitenpunt ≤ ⌊(9 − |M∖L|)/2⌋ (partitie van de 7 andere punten), via het anker ≤ 2;
* fase 2 (lijn door w): alle buren gaan door w, dus ≤ d w − 1 ≤ 6.
-/

open Finset LL EFL13Rank5 EFLA5

namespace EFLDegen

variable {F : Finset Line} {L : Line}

/-! ## Hulplemma's -/

theorem thru_hp_out (g : Space F) {x : P} (hx : x ∉ L) : (thru (Hp F L) x).card = d F L x := by
  have e : thru (Hp F L) x = thru (Anc F L) x ∪ thru (Out F L) x := by
    ext M
    simp only [mem_thru, mem_union]
    constructor
    · rintro ⟨hM, hxM⟩
      rcases hp_cases hM with rfl | h | h
      · exact absurd hxM hx
      · exact Or.inl ⟨h, hxM⟩
      · exact Or.inr ⟨h, hxM⟩
    · rintro (⟨h, hxM⟩ | ⟨h, hxM⟩)
      · exact ⟨anc_subset_hp h, hxM⟩
      · exact ⟨out_subset_hp g h, hxM⟩
  have hd : Disjoint (thru (Anc F L) x) (thru (Out F L) x) := disjoint_filter_filter anc_disjoint_out
  rw [e, card_union_of_disjoint hd]
  rfl

theorem hp_anchor_sub {a : P} (ha : a ∈ L) : (thru (Hp F L) a).erase L ⊆ thru (Anc F L) a := by
  intro M hM
  obtain ⟨hML, hM'⟩ := mem_erase.1 hM
  obtain ⟨hHp, haM⟩ := mem_thru.1 hM'
  rcases hp_cases hHp with rfl | h | h
  · exact absurd rfl hML
  · exact mem_thru.2 ⟨h, haM⟩
  · exact absurd (mem_filter.1 h).2 (not_disjoint_iff.2 ⟨a, haM, ha⟩)

theorem part_sum (g : Space F) (h5 : L.card = 5) {y : P} (hy : y ∉ L) :
    ∑ N ∈ thru (Hp F L) y, ((N \ L).card - 1) = 7 := by
  classical
  have hdisj : ((thru (Hp F L) y : Set Line)).PairwiseDisjoint (fun N => (N \ L).erase y) := by
    intro N hN N' hN' hne
    rw [Function.onFun, disjoint_left]
    intro z hz hz'
    obtain ⟨hzy, hzN⟩ := mem_erase.1 hz
    obtain ⟨-, hzN'⟩ := mem_erase.1 hz'
    have hNF := (mem_filter.1 (mem_thru.1 hN).1).1
    have hN'F := (mem_filter.1 (mem_thru.1 hN').1).1
    exact hne (g.eq hNF hN'F (Ne.symm hzy) (mem_thru.1 hN).2 (mem_sdiff.1 hzN).1 (mem_thru.1 hN').2
      (mem_sdiff.1 hzN').1)
  have hcov : (thru (Hp F L) y).biUnion (fun N => (N \ L).erase y) = (univ \ L).erase y := by
    ext z
    simp only [mem_biUnion, mem_erase, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨N, -, hzy, -, hzL⟩
      exact ⟨hzy, hzL⟩
    · rintro ⟨hzy, hzL⟩
      obtain ⟨N, hNF, hyN, hzN⟩ := g.complete y z (Ne.symm hzy)
      have h2 : 2 ≤ (N \ L).card := by
        have hsub : ({y, z} : Finset P) ⊆ N \ L := by
          intro q hq
          rcases mem_insert.1 hq with rfl | hq
          · exact mem_sdiff.2 ⟨hyN, hy⟩
          · rw [mem_singleton.1 hq]; exact mem_sdiff.2 ⟨hzN, hzL⟩
        have := card_le_card hsub
        rwa [card_pair (Ne.symm hzy)] at this
      exact ⟨N, mem_thru.2 ⟨mem_filter.2 ⟨hNF, Or.inr h2⟩, hyN⟩, hzy, hzN, hzL⟩
  have hc : ((univ \ L).erase y).card = 7 := by
    rw [card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hy⟩), card_outside_eight h5]
  rw [← hc, ← hcov, card_biUnion hdisj]
  refine sum_congr rfl (fun N hN => ?_)
  rw [card_erase_of_mem (mem_sdiff.2 ⟨(mem_thru.1 hN).2, hy⟩)]

/-- Hoogstens één lijn door p raakt H (bij |H| ≤ 1 en p ∉ H). -/
theorem le_one_meets (g : Space F) {H : Finset P} (hH : H.card ≤ 1) {p : P} (hp : p ∉ H) (S : Finset Line)
    (hSF : S ⊆ F) (hSp : ∀ N ∈ S, p ∈ N) : (S.filter (fun N => ¬ Disjoint N H)).card ≤ 1 := by
  rw [card_le_one]
  intro N hN N' hN'
  obtain ⟨hNS, hNH⟩ := mem_filter.1 hN
  obtain ⟨hN'S, hN'H⟩ := mem_filter.1 hN'
  obtain ⟨w, hwN, hwH⟩ := not_disjoint_iff.1 hNH
  obtain ⟨w', hw'N', hw'H⟩ := not_disjoint_iff.1 hN'H
  have e : w = w' := card_le_one.1 hH w hwH w' hw'H
  subst e
  exact g.eq (hSF hNS) (hSF hN'S) (by rintro rfl; exact hp hwH) (hSp N hNS) hwN (hSp N' hN'S) hw'N'

/-- Bij een anker: naast een lange lijn M hoogstens één andere lange lijn. -/
theorem anchor_long (g : Space F) (h5 : L.card = 5) {a : P} (ha : a ∈ L) {M : Line}
    (hM : M ∈ thru (Anc F L) a) (hM3 : 3 ≤ (M \ L).card) :
    ((thru (Anc F L) a).filter (fun N => N ≠ M ∧ 3 ≤ (N \ L).card)).card ≤ 1 := by
  classical
  set T := thru (Anc F L) a
  have hpd : (T : Set Line).PairwiseDisjoint (· \ L) := by
    intro N hN N' hN' hne
    rw [Function.onFun, disjoint_left]
    intro z hz hz'
    exact hne (g.eq (mem_filter.1 (mem_thru.1 hN).1).1 (mem_filter.1 (mem_thru.1 hN').1).1
      (show a ≠ z from fun e => (mem_sdiff.1 hz).2 (e ▸ ha))
      (mem_thru.1 hN).2 (mem_sdiff.1 hz).1 (mem_thru.1 hN').2 (mem_sdiff.1 hz').1)
  have hsum : ∑ N ∈ T, (N \ L).card ≤ 8 := by
    rw [← card_biUnion hpd, ← card_outside_eight h5]
    apply card_le_card
    intro z hz
    obtain ⟨N, -, hzN⟩ := mem_biUnion.1 hz
    exact mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hzN).2⟩
  set A := T.filter (fun N => N ≠ M ∧ 3 ≤ (N \ L).card)
  have hMA : M ∉ A := fun h => (mem_filter.1 h).2.1 rfl
  have hsub : insert M A ⊆ T := insert_subset hM (filter_subset _ _)
  have h1 : ∑ N ∈ insert M A, (N \ L).card ≤ 8 :=
    le_trans (sum_le_sum_of_subset hsub) hsum
  rw [sum_insert hMA] at h1
  have h2 : ∑ N ∈ A, 3 ≤ ∑ N ∈ A, (N \ L).card := sum_le_sum (fun N hN => (mem_filter.1 hN).2.2)
  have h3 : ∑ N ∈ A, 3 = A.card * 3 := sum_const_nat (fun _ _ => rfl)
  omega

/-- Lange-lijntelling in een buitenpunt y ∉ H: 2·|A| ≤ 9 − |M∖L|. -/
theorem long_count (g : Space F) (h5 : L.card = 5) {H : Finset P} (hH : H.card ≤ 1) {y : P} (hy : y ∉ L)
    (hyH : y ∉ H) {M : Line} (hM : M ∈ thru (Hp F L) y) :
    2 * ((thru (Hp F L) y).filter (fun N => N ≠ M ∧ (3 ≤ (N \ L).card ∨ ¬ Disjoint N H))).card + (M \ L).card
      ≤ 9 := by
  classical
  set T := thru (Hp F L) y
  set A := T.filter (fun N => N ≠ M ∧ (3 ≤ (N \ L).card ∨ ¬ Disjoint N H))
  have hTF : T ⊆ F := fun N hN => (mem_filter.1 (mem_thru.1 hN).1).1
  have hNL : ∀ N ∈ T, 2 ≤ (N \ L).card := by
    intro N hN
    obtain ⟨hHp, hyN⟩ := mem_thru.1 hN
    rcases (mem_filter.1 hHp).2 with rfl | h
    · exact absurd hyN hy
    · exact h
  have hsum := part_sum g h5 hy
  have hMA : M ∉ A := fun h => (mem_filter.1 h).2.1 rfl
  have hsub : insert M A ⊆ T := insert_subset hM (filter_subset _ _)
  have h1 : ∑ N ∈ insert M A, ((N \ L).card - 1) ≤ 7 := hsum ▸ sum_le_sum_of_subset hsub
  rw [sum_insert hMA] at h1
  have hmeet : (A.filter (fun N => ¬ Disjoint N H)).card ≤ 1 :=
    le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _)))
      (le_one_meets g hH hyH T hTF (fun N hN => (mem_thru.1 hN).2))
  have h2 : ∑ N ∈ A, 2 ≤ ∑ N ∈ A, (((N \ L).card - 1) + if ¬ Disjoint N H then 1 else 0) := by
    refine sum_le_sum (fun N hN => ?_)
    obtain ⟨hNT, -, hlong⟩ := mem_filter.1 hN
    have := hNL N hNT
    by_cases hm : Disjoint N H
    · simp only [hm, not_true_eq_false, ↓reduceIte]
      rcases hlong with h | h
      · omega
      · exact absurd hm h
    · simp only [hm, not_false_eq_true, ↓reduceIte]
      omega
  have hcf : ∑ N ∈ A, (if ¬ Disjoint N H then 1 else 0) = (A.filter (fun N => ¬ Disjoint N H)).card :=
    (card_filter _ _).symm
  rw [sum_add_distrib, hcf] at h2
  have h3 : ∑ N ∈ A, 2 = A.card * 2 := sum_const_nat (fun _ _ => rfl)
  have hMge := hNL M hM
  omega

/-! ## Telling per punt -/

/-- Buren van M in S door het punt p. -/
def Nb (S : Finset Line) (M : Line) (p : P) : Finset Line := S.filter (fun N => N ≠ M ∧ p ∈ N)

theorem conf_le (S : Finset Line) (M : Line) (By Ba : ℕ) (hy : ∀ y ∈ M \ L, (Nb S M y).card ≤ By)
    (ha : ∀ a ∈ M ∩ L, (Nb S M a).card ≤ Ba) :
    (S.filter (Conf M)).card ≤ (M \ L).card * By + (M ∩ L).card * Ba := by
  classical
  have hsub : S.filter (Conf M) ⊆ (M \ L).biUnion (Nb S M) ∪ (M ∩ L).biUnion (Nb S M) := by
    intro N hN
    obtain ⟨hNS, hne, hnd⟩ := mem_filter.1 hN
    obtain ⟨p, hpM, hpN⟩ := not_disjoint_iff.1 hnd
    have hp : N ∈ Nb S M p := mem_filter.2 ⟨hNS, fun e => hne e.symm, hpN⟩
    by_cases hpL : p ∈ L
    · exact mem_union_right _ (mem_biUnion.2 ⟨p, mem_inter.2 ⟨hpM, hpL⟩, hp⟩)
    · exact mem_union_left _ (mem_biUnion.2 ⟨p, mem_sdiff.2 ⟨hpM, hpL⟩, hp⟩)
  have h1 : ((M \ L).biUnion (Nb S M)).card ≤ (M \ L).card * By := by
    refine le_trans card_biUnion_le ?_
    rw [← sum_const_nat (s := M \ L) (fun _ _ => rfl)]
    exact sum_le_sum hy
  have h2 : ((M ∩ L).biUnion (Nb S M)).card ≤ (M ∩ L).card * Ba := by
    refine le_trans card_biUnion_le ?_
    rw [← sum_const_nat (s := M ∩ L) (fun _ _ => rfl)]
    exact sum_le_sum ha
  exact le_trans (card_le_card hsub) (le_trans (card_union_le _ _) (add_le_add h1 h2))

/-! ## Fasen -/

/-- Fase van een lijn: 2 als ze H67 raakt, 1 als ze ≥ 3 buitenpunten heeft, anders 0. -/
def fase (F : Finset Line) (L : Line) (M : Line) : ℕ :=
  if ¬ Disjoint M (H67 F L) then 2 else if 3 ≤ (M \ L).card then 1 else 0

theorem fase_two {M : Line} (h : ¬ Disjoint M (H67 F L)) : fase F L M = 2 := by
  simp only [fase, h, not_false_eq_true, ↓reduceIte]

theorem fase_one {M : Line} (h : Disjoint M (H67 F L)) (h3 : 3 ≤ (M \ L).card) : fase F L M = 1 := by
  simp only [fase, h, h3, not_true_eq_false, ↓reduceIte]

theorem fase_zero {M : Line} (h : Disjoint M (H67 F L)) (h3 : ¬ 3 ≤ (M \ L).card) : fase F L M = 0 := by
  simp only [fase, h, h3, not_true_eq_false, ↓reduceIte]

/-! ## Uniforme degeneratie (Lemma 1.2) -/

/-- **Lemma 1.2, uniform.** In een rang-5-ruimte met korte lijnen (≤ 4 punten buiten L) en |H67| ≤ 1 heeft elke
niet-lege S ⊆ Hp ∖ {L} een lijn met < 12 conflicten in S. -/
theorem degen_uniform (g : Space F) (hL : L ∈ F) (h5 : L.card = 5)
    (hshort : ∀ M ∈ F, M ≠ L → M.card ≤ 4) (hH : (H67 F L).card ≤ 1) :
    ∀ S ⊆ (Hp F L).erase L, S.Nonempty → ∃ M ∈ S, (S.filter (Conf M)).card < 12 := by
  intro S hS hne
  obtain ⟨M, hM, hmin⟩ := exists_min_image S (fase F L) hne
  refine ⟨M, hM, ?_⟩
  have hHL : ∀ w ∈ H67 F L, w ∉ L := fun w hw => (mem_sdiff.1 (mem_filter.1 hw).1).2
  obtain ⟨hML, hMHp⟩ := mem_erase.1 (hS hM)
  have hMF : M ∈ F := (mem_filter.1 hMHp).1
  have hM2 : 2 ≤ (M \ L).card := by
    rcases (mem_filter.1 hMHp).2 with h | h
    · exact absurd h hML
    · exact h
  have hMc : M.card ≤ 4 := hshort M hMF hML
  have hsplit : (M \ L).card + (M ∩ L).card = M.card := card_sdiff_add_card_inter M L
  have hj : (M ∩ L).card ≤ 1 := meet_le g hL hMF hML
  have hSF : ∀ N ∈ S, N ∈ Hp F L ∧ N ≠ L := fun N hN => ⟨(mem_erase.1 (hS hN)).2, (mem_erase.1 (hS hN)).1⟩
  have hMa : ∀ a ∈ M ∩ L, M ∈ thru (Anc F L) a := fun a ha =>
    hp_anchor_sub (mem_inter.1 ha).2 (mem_erase.2 ⟨hML, mem_thru.2 ⟨hMHp, (mem_inter.1 ha).1⟩⟩)
  have hanc : ∀ a ∈ M ∩ L, Nb S M a ⊆ (thru (Anc F L) a).erase M := by
    intro a ha N hN
    obtain ⟨hNS, hNM, haN⟩ := mem_filter.1 hN
    exact mem_erase.2 ⟨hNM, hp_anchor_sub (mem_inter.1 ha).2
      (mem_erase.2 ⟨(hSF N hNS).2, mem_thru.2 ⟨(hSF N hNS).1, haN⟩⟩)⟩
  have hMy : ∀ y ∈ M \ L, M ∈ thru (Hp F L) y := fun y hy => mem_thru.2 ⟨hMHp, (mem_sdiff.1 hy).1⟩
  have hout : ∀ y ∈ M \ L, Nb S M y ⊆ (thru (Hp F L) y).erase M := by
    intro y _ N hN
    obtain ⟨hNS, hNM, hyN⟩ := mem_filter.1 hN
    exact mem_erase.2 ⟨hNM, mem_thru.2 ⟨(hSF N hNS).1, hyN⟩⟩
  by_cases h2 : ¬ Disjoint M (H67 F L)
  · -- fase 2: alle lijnen van S gaan door w
    obtain ⟨w, hwM, hwH⟩ := not_disjoint_iff.1 h2
    have hall : ∀ N ∈ S, w ∈ N := by
      intro N hN
      have hle := hmin N hN
      rw [fase_two h2] at hle
      have hN2 : ¬ Disjoint N (H67 F L) := by
        intro hd
        by_cases h3 : 3 ≤ (N \ L).card
        · rw [fase_one hd h3] at hle; omega
        · rw [fase_zero hd h3] at hle; omega
      obtain ⟨w', hw'N, hw'H⟩ := not_disjoint_iff.1 hN2
      rwa [card_le_one.1 hH w hwH w' hw'H]
    have hsub : S.filter (Conf M) ⊆ (thru (Hp F L) w).erase M := by
      intro N hN
      obtain ⟨hNS, hC⟩ := mem_filter.1 hN
      exact mem_erase.2 ⟨fun e => hC.1 e.symm, mem_thru.2 ⟨(hSF N hNS).1, hall N hNS⟩⟩
    have hwL := hHL w hwH
    have hc := card_le_card hsub
    rw [card_erase_of_mem (mem_thru.2 ⟨hMHp, hwM⟩), thru_hp_out g hwL] at hc
    have := outside_budget5 g h5 hwL
    omega
  · have hMH : Disjoint M (H67 F L) := not_not.1 h2
    have hyH : ∀ y ∈ M \ L, y ∉ H67 F L := fun y hy => disjoint_left.1 hMH (mem_sdiff.1 hy).1
    by_cases h1 : 3 ≤ (M \ L).card
    · -- fase 1: buren zijn lang of raken H67
      have hlongN : ∀ N ∈ S, 3 ≤ (N \ L).card ∨ ¬ Disjoint N (H67 F L) := by
        intro N hN
        have hle := hmin N hN
        rw [fase_one hMH h1] at hle
        by_cases hd : Disjoint N (H67 F L)
        · by_cases h3 : 3 ≤ (N \ L).card
          · exact Or.inl h3
          · rw [fase_zero hd h3] at hle; omega
        · exact Or.inr hd
      have hy : ∀ y ∈ M \ L, (Nb S M y).card ≤ (9 - (M \ L).card) / 2 := by
        intro y hy
        have hsub : Nb S M y ⊆ (thru (Hp F L) y).filter
            (fun N => N ≠ M ∧ (3 ≤ (N \ L).card ∨ ¬ Disjoint N (H67 F L))) := by
          intro N hN
          obtain ⟨hNS, hNM, hyN⟩ := mem_filter.1 hN
          exact mem_filter.2 ⟨mem_thru.2 ⟨(hSF N hNS).1, hyN⟩, hNM, hlongN N hNS⟩
        have := long_count g h5 hH (mem_sdiff.1 hy).2 (hyH y hy) (hMy y hy)
        have := card_le_card hsub
        omega
      have ha : ∀ a ∈ M ∩ L, (Nb S M a).card ≤ 2 := by
        intro a ha
        have haL := (mem_inter.1 ha).2
        have hsub : Nb S M a ⊆ (thru (Anc F L) a).filter (fun N => N ≠ M ∧ 3 ≤ (N \ L).card) ∪
            (thru (Anc F L) a).filter (fun N => ¬ Disjoint N (H67 F L)) := by
          intro N hN
          have hN' := mem_erase.1 (hanc a ha hN)
          rcases hlongN N (mem_filter.1 hN).1 with h | h
          · exact mem_union_left _ (mem_filter.2 ⟨hN'.2, hN'.1, h⟩)
          · exact mem_union_right _ (mem_filter.2 ⟨hN'.2, h⟩)
        have e1 := anchor_long g h5 haL (hMa a ha) h1
        have e2 := le_one_meets g hH (fun h => hHL a h haL) (thru (Anc F L) a)
          (fun N hN => (mem_filter.1 (mem_thru.1 hN).1).1) (fun N hN => (mem_thru.1 hN).2)
        exact le_trans (card_le_card hsub) (le_trans (card_union_le _ _) (add_le_add e1 e2))
      have hc := conf_le S M _ _ hy ha
      have hk : (M \ L).card = 3 ∨ (M \ L).card = 4 := by omega
      rcases hk with hk | hk <;> rw [hk] at hc hsplit <;> omega
    · -- fase 0: korte lijn, graadtelling
      have hk : (M \ L).card = 2 := by omega
      have hy : ∀ y ∈ M \ L, (Nb S M y).card ≤ 4 := by
        intro y hy
        have hyL := (mem_sdiff.1 hy).2
        have hc := card_le_card (hout y hy)
        rw [card_erase_of_mem (hMy y hy), thru_hp_out g hyL] at hc
        have hd : ¬ 6 ≤ d F L y := fun h6 => hyH y hy (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hyL⟩, h6⟩)
        omega
      have ha : ∀ a ∈ M ∩ L, (Nb S M a).card ≤ 3 := by
        intro a ha
        have hc := card_le_card (hanc a ha)
        rw [card_erase_of_mem (hMa a ha)] at hc
        have := r_le_four g hL h5 (mem_inter.1 ha).2
        unfold r at this
        omega
      have hc := conf_le S M _ _ hy ha
      rw [hk] at hc
      omega

/-- **Degen uit de meetkunde.** Geen aanname over M0 nodig. -/
theorem degen_meetkundig (g : Space F) (hL : L ∈ F) (h5 : L.card = 5)
    (hshort : ∀ M ∈ F, M ≠ L → M.card ≤ 4) (hH : (H67 F L).card ≤ 1) (M0 : Finset Line) :
    Degen F L M0 := by
  intro S hS hne
  refine degen_uniform g hL h5 hshort hH S (fun N hN => ?_) hne
  obtain ⟨hNHp, hNi⟩ := mem_sdiff.1 (hS hN)
  exact mem_erase.2 ⟨fun e => hNi (e ▸ mem_insert_self _ _), hNHp⟩

/-- **A4, tak Pr = ∅, uniform.** Zonder open geometrische hypothese. -/
theorem a4_prleeg_uniform {F : Finset Line} {L : Line} {M0 : Finset Line}
    (g : Space F) (hL : L ∈ F) (h5 : L.card = 5)
    (hshort : ∀ M ∈ F, M ≠ L → M.card ≤ 4) (hH : (H67 F L).card ≤ 1)
    (hM0F : M0 ⊆ Out F L) (hM0 : ∀ M ∈ M0, ∀ N ∈ M0, M ≠ N → Disjoint M N)
    (hPr : PrRule F L M0 = ∅) (hrest : ¬ A5 F L M0) :
    EFL13Completion.Colorable F :=
  a4_prleeg g hL h5 hM0F hM0 (degen_meetkundig g hL h5 hshort hH M0) hPr hrest

/-- **Dezelfde stelling met de DeelI-invoer.** -/
theorem a4_prleeg_deelI {F : Finset Line} {L : Line} {M0 : Finset Line}
    (h : DeelI F L M0) (hPr : PrRule F L M0 = ∅) (hrest : ¬ A5 F L M0) :
    EFL13Completion.Colorable F := by
  obtain ⟨g, hL, h5, hshort, -, hH, ⟨hM0F, hM0, -⟩, -⟩ := h
  exact a4_prleeg_uniform g hL h5 hshort hH hM0F hM0 hPr hrest

end EFLDegen
