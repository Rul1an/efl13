module
public import EFL13.R6.H6Color
@[expose] public section

/-!
# Volledige 6-kleuringsstelling voor 6-punts lineaire ruimten (`H6Bridge`)

Antigravity — Gemini 4 Neon (Extra High), 7 december 2026. Privé en lokaal.

Voltooit `H6Color` met:
1. De 3 resterende gevallen met snijdende 3-lijnen (`sp6_four_triples_colorable`,
   `sp6_three_triples_colorable`, `sp6_two_triples_colorable`), elk door directe gesloten
   gevalsplitsing rond `star(5)` zonder eindige zoekruimte.
2. Permutatie-normalisatie (`exists_perm_fixing`) en de universele stelling
   `space6_r2_six_colorable` voor elke `LinearSpace6` met `r ≤ 2`.
3. De directe brug `hp_sub_r2_six_colorable` voor willekeurige deelverzamelingen `H ⊆ Hp F L`
   gelegen op een 6-punts buitenverzameling `Y = (univ \ L).erase x₀` met `r_H ≤ 2`
   (zonder enige nevenvoorwaarde: werkt gelijk voor `|S₆| = 1`, Type 2B en Type 2A).
-/

namespace EFL13Rank6
open Finset LL

/-! ## 1. Hulplemma: 6-kleuring vanuit een expliciete lijst lijnen -/

private theorem color_of_line_list {S : Finset (Finset (Fin 6))}
    (anc : Finset (Fin 6) → Option (Fin 6))
    (lines : List (Finset (Fin 6)))
    (hS_sub : ∀ M ∈ S, M ∈ lines)
    (cols : Fin lines.length → Fin 6)
    (hdisj : ∀ i j : Fin lines.length, i ≠ j → cols i = cols j →
      Disjoint (lines.get i) (lines.get j))
    (hanc : ∀ i j : Fin lines.length, i.val < j.val → cols i = cols j →
      lines.get i ∈ S → lines.get j ∈ S →
      ∀ k, ¬ (anc (lines.get i) = some k ∧ anc (lines.get j) = some k)) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  classical
  let col : Finset (Fin 6) → Fin 6 := fun M =>
    if h : ∃ i : Fin lines.length, lines.get i = M then cols (Classical.choose h) else 0
  refine ⟨col, ?_⟩
  intro M hMS N hNS hne hconf hEq
  have hM : ∃ i : Fin lines.length, lines.get i = M := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 (hS_sub M hMS); exact ⟨i, hi⟩
  have hN : ∃ j : Fin lines.length, lines.get j = N := by
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 (hS_sub N hNS); exact ⟨j, hj⟩
  set i := Classical.choose hM
  set j := Classical.choose hN
  have hi : lines.get i = M := Classical.choose_spec hM
  have hj : lines.get j = N := Classical.choose_spec hN
  have hij : i ≠ j := fun h => hne (hi.symm.trans ((congrArg lines.get h).trans hj))
  have hcEq : cols i = cols j := by
    simpa only [col, dite_eq_left hM, dite_eq_left hN] using hEq
  rcases hconf with hnd | ⟨k, hk1, hk2⟩
  · exact hnd (hi ▸ hj ▸ hdisj i j hij hcEq)
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hanc i j hlt hcEq (hi ▸ hMS) (hj ▸ hNS) k ⟨hi ▸ hk1, hj ▸ hk2⟩
    · exact hanc j i hgt hcEq.symm (hj ▸ hNS) (hi ▸ hMS) k ⟨hj ▸ hk2, hi ▸ hk1⟩

/-! ## 2. Anker-exclusiviteit voor `star(5)` -/

/-- Twee lijnen die `5` bevatten kunnen nooit hetzelfde anker hebben, dus geen enkele lijn kan met
twee verschillende lijnen door `5` ankerverbonden zijn. -/
private theorem not_both_anc_with_five {S : Finset (Finset (Fin 6))}
    (anc : Finset (Fin 6) → Option (Fin 6))
    (hanc_disj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N)
    {A B C : Finset (Fin 6)} (hAS : A ∈ S) (hBS : B ∈ S) (hAB : A ≠ B)
    (h5A : (5 : Fin 6) ∈ A) (h5B : (5 : Fin 6) ∈ B)
    (hAC : ∃ k, anc A = some k ∧ anc C = some k)
    (hBC : ∃ k, anc B = some k ∧ anc C = some k) : False := by
  obtain ⟨k1, hA1, hC1⟩ := hAC
  obtain ⟨k2, hB2, hC2⟩ := hBC
  have hk : k1 = k2 := Option.some.inj (hC1.symm.trans hC2)
  subst hk
  exact disjoint_left.1 (hanc_disj A hAS B hBS hAB k1 hA1 hB2) h5A h5B

/-- Een lijn `A ∈ S` kan hoogstens één ankerpartner `B ≠ A` in `S` hebben (wegens `r ≤ 2`). -/
private theorem not_two_anc_partners {S : Finset (Finset (Fin 6))}
    (anc : Finset (Fin 6) → Option (Fin 6))
    (hanc_card : ∀ k : Fin 6, (S.filter (fun M => anc M = some k)).card ≤ 2)
    {A B C : Finset (Fin 6)} (hAS : A ∈ S) (hBS : B ∈ S) (hCS : C ∈ S)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (h1 : ∃ k, anc A = some k ∧ anc B = some k)
    (h2 : ∃ k, anc A = some k ∧ anc C = some k) : False := by
  obtain ⟨k1, hA1, hB1⟩ := h1
  obtain ⟨k2, hA2, hC2⟩ := h2
  have hk : k1 = k2 := Option.some.inj (hA1.symm.trans hA2)
  subst hk
  have hsub : ({A, B, C} : Finset (Finset (Fin 6))) ⊆ S.filter (fun M => anc M = some k1) := by
    intro M hM
    rcases mem_insert.1 hM with rfl | hM
    · exact mem_filter.2 ⟨hAS, hA1⟩
    · rcases mem_insert.1 hM with rfl | hM
      · exact mem_filter.2 ⟨hBS, hB1⟩
      · rw [mem_singleton.1 hM]; exact mem_filter.2 ⟨hCS, hC2⟩
  have h3 : ({A, B, C} : Finset (Finset (Fin 6))).card = 3 := by
    rw [card_insert_of_notMem (by simp [hAB, hAC]), card_pair hBC]
  have := (h3 ▸ card_le_card hsub).trans (hanc_card k1)
  omega

/-! ## 3. Geval 4C.1 (`sp6[1]`): 4 snijdende 3-lijnen -/

private def sp1Lines : List (Finset (Fin 6)) :=
  [{0, 5}, {1, 3, 5}, {2, 4, 5}, {0, 1, 2}, {0, 3, 4}, {1, 4}, {2, 3}]

private theorem sp1_pair_outside :
    ∀ u v : Fin 6, u ≠ v →
      ¬ ({u, v} ⊆ ({0, 1, 2} : Finset (Fin 6))) →
      ¬ ({u, v} ⊆ ({0, 3, 4} : Finset (Fin 6))) →
      ¬ ({u, v} ⊆ ({1, 3, 5} : Finset (Fin 6))) →
      ¬ ({u, v} ⊆ ({2, 4, 5} : Finset (Fin 6))) →
      ({u, v} : Finset (Fin 6)) = {0, 5} ∨
      ({u, v} : Finset (Fin 6)) = {1, 4} ∨
      ({u, v} : Finset (Fin 6)) = {2, 3} := by
  decide

private def sp1ColA : Fin sp1Lines.length → Fin 6 :=
  fun i => ([0, 1, 2, 3, 4, 0, 5] : List (Fin 6)).getD i.val 0

private def sp1ColB : Fin sp1Lines.length → Fin 6 :=
  fun i => ([0, 1, 2, 3, 4, 5, 0] : List (Fin 6)).getD i.val 0

private theorem sp1_colA_disj :
    ∀ i j : Fin sp1Lines.length, i ≠ j → sp1ColA i = sp1ColA j →
      Disjoint (sp1Lines.get i) (sp1Lines.get j) := by
  decide

private theorem sp1_colA_same :
    ∀ i j : Fin sp1Lines.length, i.val < j.val → sp1ColA i = sp1ColA j →
      i = ⟨0, by decide⟩ ∧ j = ⟨5, by decide⟩ := by
  decide

private theorem sp1_colB_disj :
    ∀ i j : Fin sp1Lines.length, i ≠ j → sp1ColB i = sp1ColB j →
      Disjoint (sp1Lines.get i) (sp1Lines.get j) := by
  decide

private theorem sp1_colB_same :
    ∀ i j : Fin sp1Lines.length, i.val < j.val → sp1ColB i = sp1ColB j →
      i = ⟨0, by decide⟩ ∧ j = ⟨6, by decide⟩ := by
  decide

theorem sp6_four_triples_colorable
    {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    (hT1 : ({0, 1, 2} : Finset (Fin 6)) ∈ S)
    (hT2 : ({0, 3, 4} : Finset (Fin 6)) ∈ S)
    (hT3 : ({1, 3, 5} : Finset (Fin 6)) ∈ S)
    (hT4 : ({2, 4, 5} : Finset (Fin 6)) ∈ S)
    (anc : Finset (Fin 6) → Option (Fin 6))
    (hanc_card : ∀ k : Fin 6, (S.filter (fun M => anc M = some k)).card ≤ 2) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  have hS_sub : ∀ M ∈ S, M ∈ sp1Lines := by
    intro M hM
    by_cases h1 : M = {0, 1, 2}; · rw [h1]; decide
    by_cases h2 : M = {0, 3, 4}; · rw [h2]; decide
    by_cases h3 : M = {1, 3, 5}; · rw [h3]; decide
    by_cases h4 : M = {2, 4, 5}; · rw [h4]; decide
    obtain ⟨u, huM, v, hvM, huv⟩ := one_lt_card.1 (show 1 < M.card by have := hS.size_ge M hM; omega)
    have hnot : ∀ T ∈ S, M ≠ T → ¬ ({u, v} ⊆ T) := fun T hTS hMT hsub =>
      hMT (ls6_eq hS hM hTS huv huM hvM (hsub (mem_insert_self _ _))
        (hsub (mem_insert_of_mem (mem_singleton_self _))))
    have huv_or := sp1_pair_outside u v huv (hnot _ hT1 h1) (hnot _ hT2 h2) (hnot _ hT3 h3) (hnot _ hT4 h4)
    have hM_eq : M = {u, v} := by
      ext w; constructor
      · intro hwM
        by_contra hnotuv
        have hwu : w ≠ u := fun h => hnotuv (h ▸ mem_insert_self _ _)
        have hwv : w ≠ v := fun h => hnotuv (h ▸ mem_insert_of_mem (mem_singleton_self _))
        have hnot' : ∀ T ∈ S, M ≠ T → ¬ ({u, w} ⊆ T) := fun T hTS hMT hsub =>
          hMT (ls6_eq hS hM hTS hwu.symm huM hwM (hsub (mem_insert_self _ _))
            (hsub (mem_insert_of_mem (mem_singleton_self _))))
        have huw_or := sp1_pair_outside u w hwu.symm (hnot' _ hT1 h1) (hnot' _ hT2 h2) (hnot' _ hT3 h3) (hnot' _ hT4 h4)
        have hne_pair : ({u, v} : Finset (Fin 6)) ≠ {u, w} := fun h => by
          have : w ∈ ({u, v} : Finset (Fin 6)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
          exact hnotuv this
        have hu_both : u ∈ ({u, v} : Finset (Fin 6)) ∧ u ∈ ({u, w} : Finset (Fin 6)) :=
          ⟨mem_insert_self _ _, mem_insert_self _ _⟩
        rcases huv_or with hA | hA | hA <;> rcases huw_or with hB | hB | hB
        · exact hne_pair (hA.trans hB.symm)
        · rw [hA, hB] at hu_both; exact disjoint_left.1 (by decide : Disjoint ({0, 5} : Finset (Fin 6)) {1, 4}) hu_both.1 hu_both.2
        · rw [hA, hB] at hu_both; exact disjoint_left.1 (by decide : Disjoint ({0, 5} : Finset (Fin 6)) {2, 3}) hu_both.1 hu_both.2
        · rw [hA, hB] at hu_both; exact disjoint_left.1 (by decide : Disjoint ({1, 4} : Finset (Fin 6)) {0, 5}) hu_both.1 hu_both.2
        · exact hne_pair (hA.trans hB.symm)
        · rw [hA, hB] at hu_both; exact disjoint_left.1 (by decide : Disjoint ({1, 4} : Finset (Fin 6)) {2, 3}) hu_both.1 hu_both.2
        · rw [hA, hB] at hu_both; exact disjoint_left.1 (by decide : Disjoint ({2, 3} : Finset (Fin 6)) {0, 5}) hu_both.1 hu_both.2
        · rw [hA, hB] at hu_both; exact disjoint_left.1 (by decide : Disjoint ({2, 3} : Finset (Fin 6)) {1, 4}) hu_both.1 hu_both.2
        · exact hne_pair (hA.trans hB.symm)
      · intro hw; rcases mem_insert.1 hw with rfl | hw
        · exact huM
        · rw [mem_singleton.1 hw]; exact hvM
    rw [hM_eq]
    rcases huv_or with hA | hA | hA <;> rw [hA] <;> decide
  by_cases hp : ({0, 5} : Finset (Fin 6)) ∈ S ∧ ({1, 4} : Finset (Fin 6)) ∈ S ∧
      ∃ k, anc {0, 5} = some k ∧ anc {1, 4} = some k
  · -- Gebruik kleur B: {0, 5} en {2, 3} delen kleur 0!
    refine color_of_line_list anc sp1Lines hS_sub sp1ColB sp1_colB_disj ?_
    intro i j hlt hc hiS hjS k ⟨hk1, hk2⟩
    obtain ⟨rfl, rfl⟩ := sp1_colB_same i j hlt hc
    exact not_two_anc_partners anc hanc_card hp.1 hp.2.1 hjS (by decide) (by decide) (by decide)
      hp.2.2 ⟨k, hk1, hk2⟩
  · -- Gebruik kleur A: {0, 5} en {1, 4} delen kleur 0!
    refine color_of_line_list anc sp1Lines hS_sub sp1ColA sp1_colA_disj ?_
    intro i j hlt hc hiS hjS k ⟨hk1, hk2⟩
    obtain ⟨rfl, rfl⟩ := sp1_colA_same i j hlt hc
    exact hp ⟨hiS, hjS, k, hk1, hk2⟩

/-! ## 4. Geval 4C.2 (`sp6[4]`): precies 3 snijdende 3-lijnen -/

private def sp4Lines : List (Finset (Fin 6)) :=
  -- 0..3: star(5) = {0,5}, {1,3,5}, {2,5}, {4,5}
  -- 4..8: rem = T1={0,1,2}, T2={0,3,4}, e14={1,4}, e23={2,3}, e24={2,4}
  [{0, 5}, {1, 3, 5}, {2, 5}, {4, 5}, {0, 1, 2}, {0, 3, 4}, {1, 4}, {2, 3}, {2, 4}]

private theorem sp4Lines_get_inj :
    ∀ a b : Fin sp4Lines.length, sp4Lines.get a = sp4Lines.get b → a = b := by
  decide

private theorem sp4_pair_outside :
    ∀ u v : Fin 6, u ≠ v →
      ¬ ({u, v} ⊆ ({0, 1, 2} : Finset (Fin 6))) →
      ¬ ({u, v} ⊆ ({0, 3, 4} : Finset (Fin 6))) →
      ¬ ({u, v} ⊆ ({1, 3, 5} : Finset (Fin 6))) →
      ({u, v} : Finset (Fin 6)) ∈ sp4Lines := by
  decide

private def sp4ColsList (idx : Fin 8) : List (Fin 6) :=
  match idx with
  | 0 => [0, 1, 2, 4,  3, 5, 2, 4, 1] -- p1≠4, p2≠2, p4≠3
  | 1 => [0, 1, 2, 4,  3, 2, 0, 4, 1] -- p1≠4, p2=2, p4≠3
  | 2 => [0, 1, 2, 4,  4, 5, 2, 0, 1] -- p1≠4, p2≠2, p4=3
  | 3 => [0, 1, 2, 4,  4, 2, 0, 3, 1] -- p1≠4, p2=2, p4=3
  | 4 => [0, 1, 2, 4,  3, 5, 2, 4, 0] -- p1=4, p2≠2, p4≠3
  | 5 => [0, 1, 2, 4,  3, 2, 5, 4, 0] -- p1=4, p2=2, p4≠3
  | 6 => [0, 1, 2, 4,  4, 5, 2, 3, 0] -- p1=4, p2≠2, p4=3
  | 7 => [0, 1, 2, 4,  4, 2, 3, 5, 0] -- p1=4, p2=2, p4=3

private def sp4Cols (idx : Fin 8) (i : Fin sp4Lines.length) : Fin 6 :=
  (sp4ColsList idx).getD i.val 0

private theorem sp4Cols_disj :
    ∀ idx : Fin 8, ∀ i j : Fin sp4Lines.length, i ≠ j → sp4Cols idx i = sp4Cols idx j →
      Disjoint (sp4Lines.get i) (sp4Lines.get j) := by
  intro idx; fin_cases idx <;> decide

private theorem sp4Cols_same (idx : Fin 8) :
    ∀ i j : Fin sp4Lines.length, i.val < j.val → sp4Cols idx i = sp4Cols idx j →
      match idx with
      | 0 => (i.val = 1 ∧ j.val = 8) ∨ (i.val = 2 ∧ j.val = 6) ∨ (i.val = 3 ∧ j.val = 7)
      | 1 => (i.val = 0 ∧ j.val = 6) ∨ (i.val = 1 ∧ j.val = 8) ∨ (i.val = 2 ∧ j.val = 5) ∨ (i.val = 3 ∧ j.val = 7)
      | 2 => (i.val = 0 ∧ j.val = 7) ∨ (i.val = 1 ∧ j.val = 8) ∨ (i.val = 2 ∧ j.val = 6) ∨ (i.val = 3 ∧ j.val = 4)
      | 3 => (i.val = 0 ∧ j.val = 6) ∨ (i.val = 1 ∧ j.val = 8) ∨ (i.val = 2 ∧ j.val = 5) ∨ (i.val = 3 ∧ j.val = 4)
      | 4 => (i.val = 0 ∧ j.val = 8) ∨ (i.val = 2 ∧ j.val = 6) ∨ (i.val = 3 ∧ j.val = 7)
      | 5 => (i.val = 0 ∧ j.val = 8) ∨ (i.val = 2 ∧ j.val = 5) ∨ (i.val = 3 ∧ j.val = 7)
      | 6 => (i.val = 0 ∧ j.val = 8) ∨ (i.val = 2 ∧ j.val = 6) ∨ (i.val = 3 ∧ j.val = 4)
      | 7 => (i.val = 0 ∧ j.val = 8) ∨ (i.val = 2 ∧ j.val = 5) ∨ (i.val = 3 ∧ j.val = 4) := by
  fin_cases idx <;> decide

theorem sp6_three_triples_colorable
    {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    (hT1 : ({0, 1, 2} : Finset (Fin 6)) ∈ S)
    (hT2 : ({0, 3, 4} : Finset (Fin 6)) ∈ S)
    (hT3 : ({1, 3, 5} : Finset (Fin 6)) ∈ S)
    (hno4 : ∀ M ∈ S, M ≠ {0, 1, 2} → M ≠ {0, 3, 4} → M ≠ {1, 3, 5} → M.card = 2)
    (anc : Finset (Fin 6) → Option (Fin 6))
    (hanc_card : ∀ k : Fin 6, (S.filter (fun M => anc M = some k)).card ≤ 2)
    (hanc_disj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  have hS_sub : ∀ M ∈ S, M ∈ sp4Lines := by
    intro M hM
    by_cases h1 : M = {0, 1, 2}; · rw [h1]; decide
    by_cases h2 : M = {0, 3, 4}; · rw [h2]; decide
    by_cases h3 : M = {1, 3, 5}; · rw [h3]; decide
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 (hno4 M hM h1 h2 h3)
    have hnot : ∀ T ∈ S, ({u, v} : Finset (Fin 6)) ≠ T → ¬ ({u, v} ⊆ T) := fun T hTS hMT hsub =>
      hMT (ls6_eq hS hM hTS huv (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
        (hsub (mem_insert_self _ _)) (hsub (mem_insert_of_mem (mem_singleton_self _))))
    exact sp4_pair_outside u v huv (hnot _ hT1 h1) (hnot _ hT2 h2) (hnot _ hT3 h3)
  -- Ankerrelatie afkorting tussen lijnen i, j uit sp4Lines:
  let paired (i j : Fin sp4Lines.length) : Prop :=
    sp4Lines.get i ∈ S ∧ sp4Lines.get j ∈ S ∧
      ∃ k, anc (sp4Lines.get i) = some k ∧ anc (sp4Lines.get j) = some k
  -- Hulplemma: als twee sterlijnen met hetzelfde doel-index botsen → onmogelijk!
  have hstar_excl : ∀ (a b c : Fin sp4Lines.length), a ≠ b →
      (5 : Fin 6) ∈ sp4Lines.get a → (5 : Fin 6) ∈ sp4Lines.get b →
      paired a c → paired b c → False := fun a b c hab h5a h5b h1 h2 =>
    not_both_anc_with_five anc hanc_disj h1.1 h2.1
      (fun h => hab (sp4Lines_get_inj a b h)) h5a h5b h1.2.2 h2.2.2
  have hpart_excl : ∀ (a b c : Fin sp4Lines.length), a ≠ b → a ≠ c → b ≠ c →
      paired a b → paired a c → False := fun a b c hab hac hbc h1 h2 =>
    not_two_anc_partners anc hanc_card h1.1 h1.2.1 h2.2.1
      (fun h => hab (sp4Lines_get_inj a b h))
      (fun h => hac (sp4Lines_get_inj a c h))
      (fun h => hbc (sp4Lines_get_inj b c h))
      h1.2.2 h2.2.2
  let i0 : Fin sp4Lines.length := ⟨0, by decide⟩
  let i1 : Fin sp4Lines.length := ⟨1, by decide⟩
  let i2 : Fin sp4Lines.length := ⟨2, by decide⟩
  let i3 : Fin sp4Lines.length := ⟨3, by decide⟩
  let i4 : Fin sp4Lines.length := ⟨4, by decide⟩
  let i5 : Fin sp4Lines.length := ⟨5, by decide⟩
  let i6 : Fin sp4Lines.length := ⟨6, by decide⟩
  let i7 : Fin sp4Lines.length := ⟨7, by decide⟩
  let i8 : Fin sp4Lines.length := ⟨8, by decide⟩
  by_cases h18 : paired i1 i8 <;> by_cases h26 : paired i2 i6 <;> by_cases h37 : paired i3 i7
  · -- idx 7: (0,8), (2,5), (3,4)
    refine color_of_line_list anc sp4Lines hS_sub (sp4Cols 7) (sp4Cols_disj 7) ?_
    intro i j hlt hc hiS hjS k hk
    have hpair : paired i j := ⟨hiS, hjS, k, hk⟩
    rcases sp4Cols_same 7 i j hlt hc with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have : i = i0 := Fin.ext hi; have : j = i8 := Fin.ext hj; subst_vars
      exact hstar_excl i0 i1 i8 (by decide) (by decide) (by decide) hpair h18
    · have : i = i2 := Fin.ext hi; have : j = i5 := Fin.ext hj; subst_vars
      exact hpart_excl i2 i5 i6 (by decide) (by decide) (by decide) hpair h26
    · have : i = i3 := Fin.ext hi; have : j = i4 := Fin.ext hj; subst_vars
      exact hpart_excl i3 i4 i7 (by decide) (by decide) (by decide) hpair h37
  · -- idx 5: (0,8), (2,5), (3,7)
    refine color_of_line_list anc sp4Lines hS_sub (sp4Cols 5) (sp4Cols_disj 5) ?_
    intro i j hlt hc hiS hjS k hk
    have hpair : paired i j := ⟨hiS, hjS, k, hk⟩
    rcases sp4Cols_same 5 i j hlt hc with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have : i = i0 := Fin.ext hi; have : j = i8 := Fin.ext hj; subst_vars
      exact hstar_excl i0 i1 i8 (by decide) (by decide) (by decide) hpair h18
    · have : i = i2 := Fin.ext hi; have : j = i5 := Fin.ext hj; subst_vars
      exact hpart_excl i2 i5 i6 (by decide) (by decide) (by decide) hpair h26
    · have : i = i3 := Fin.ext hi; have : j = i7 := Fin.ext hj; subst_vars
      exact h37 hpair
  · -- idx 6: (0,8), (2,6), (3,4)
    refine color_of_line_list anc sp4Lines hS_sub (sp4Cols 6) (sp4Cols_disj 6) ?_
    intro i j hlt hc hiS hjS k hk
    have hpair : paired i j := ⟨hiS, hjS, k, hk⟩
    rcases sp4Cols_same 6 i j hlt hc with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have : i = i0 := Fin.ext hi; have : j = i8 := Fin.ext hj; subst_vars
      exact hstar_excl i0 i1 i8 (by decide) (by decide) (by decide) hpair h18
    · have : i = i2 := Fin.ext hi; have : j = i6 := Fin.ext hj; subst_vars
      exact h26 hpair
    · have : i = i3 := Fin.ext hi; have : j = i4 := Fin.ext hj; subst_vars
      exact hpart_excl i3 i4 i7 (by decide) (by decide) (by decide) hpair h37
  · -- idx 4: (0,8), (2,6), (3,7)
    refine color_of_line_list anc sp4Lines hS_sub (sp4Cols 4) (sp4Cols_disj 4) ?_
    intro i j hlt hc hiS hjS k hk
    have hpair : paired i j := ⟨hiS, hjS, k, hk⟩
    rcases sp4Cols_same 4 i j hlt hc with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have : i = i0 := Fin.ext hi; have : j = i8 := Fin.ext hj; subst_vars
      exact hstar_excl i0 i1 i8 (by decide) (by decide) (by decide) hpair h18
    · have : i = i2 := Fin.ext hi; have : j = i6 := Fin.ext hj; subst_vars
      exact h26 hpair
    · have : i = i3 := Fin.ext hi; have : j = i7 := Fin.ext hj; subst_vars
      exact h37 hpair
  · -- idx 3: (0,6), (1,8), (2,5), (3,4)
    refine color_of_line_list anc sp4Lines hS_sub (sp4Cols 3) (sp4Cols_disj 3) ?_
    intro i j hlt hc hiS hjS k hk
    have hpair : paired i j := ⟨hiS, hjS, k, hk⟩
    rcases sp4Cols_same 3 i j hlt hc with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have : i = i0 := Fin.ext hi; have : j = i6 := Fin.ext hj; subst_vars
      exact hstar_excl i0 i2 i6 (by decide) (by decide) (by decide) hpair h26
    · have : i = i1 := Fin.ext hi; have : j = i8 := Fin.ext hj; subst_vars
      exact h18 hpair
    · have : i = i2 := Fin.ext hi; have : j = i5 := Fin.ext hj; subst_vars
      exact hpart_excl i2 i5 i6 (by decide) (by decide) (by decide) hpair h26
    · have : i = i3 := Fin.ext hi; have : j = i4 := Fin.ext hj; subst_vars
      exact hpart_excl i3 i4 i7 (by decide) (by decide) (by decide) hpair h37
  · -- idx 1: (0,6), (1,8), (2,5), (3,7)
    refine color_of_line_list anc sp4Lines hS_sub (sp4Cols 1) (sp4Cols_disj 1) ?_
    intro i j hlt hc hiS hjS k hk
    have hpair : paired i j := ⟨hiS, hjS, k, hk⟩
    rcases sp4Cols_same 1 i j hlt hc with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have : i = i0 := Fin.ext hi; have : j = i6 := Fin.ext hj; subst_vars
      exact hstar_excl i0 i2 i6 (by decide) (by decide) (by decide) hpair h26
    · have : i = i1 := Fin.ext hi; have : j = i8 := Fin.ext hj; subst_vars
      exact h18 hpair
    · have : i = i2 := Fin.ext hi; have : j = i5 := Fin.ext hj; subst_vars
      exact hpart_excl i2 i5 i6 (by decide) (by decide) (by decide) hpair h26
    · have : i = i3 := Fin.ext hi; have : j = i7 := Fin.ext hj; subst_vars
      exact h37 hpair
  · -- idx 2: (0,7), (1,8), (2,6), (3,4)
    refine color_of_line_list anc sp4Lines hS_sub (sp4Cols 2) (sp4Cols_disj 2) ?_
    intro i j hlt hc hiS hjS k hk
    have hpair : paired i j := ⟨hiS, hjS, k, hk⟩
    rcases sp4Cols_same 2 i j hlt hc with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have : i = i0 := Fin.ext hi; have : j = i7 := Fin.ext hj; subst_vars
      exact hstar_excl i0 i3 i7 (by decide) (by decide) (by decide) hpair h37
    · have : i = i1 := Fin.ext hi; have : j = i8 := Fin.ext hj; subst_vars
      exact h18 hpair
    · have : i = i2 := Fin.ext hi; have : j = i6 := Fin.ext hj; subst_vars
      exact h26 hpair
    · have : i = i3 := Fin.ext hi; have : j = i4 := Fin.ext hj; subst_vars
      exact hpart_excl i3 i4 i7 (by decide) (by decide) (by decide) hpair h37
  · -- idx 0: (1,8), (2,6), (3,7)
    refine color_of_line_list anc sp4Lines hS_sub (sp4Cols 0) (sp4Cols_disj 0) ?_
    intro i j hlt hc hiS hjS k hk
    have hpair : paired i j := ⟨hiS, hjS, k, hk⟩
    rcases sp4Cols_same 0 i j hlt hc with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have : i = i1 := Fin.ext hi; have : j = i8 := Fin.ext hj; subst_vars
      exact h18 hpair
    · have : i = i2 := Fin.ext hi; have : j = i6 := Fin.ext hj; subst_vars
      exact h26 hpair
    · have : i = i3 := Fin.ext hi; have : j = i7 := Fin.ext hj; subst_vars
      exact h37 hpair

/-! ## 5. Geval 4C.3 (`sp6[5]`): precies 2 snijdende 3-lijnen -/

private def sp5Lines : List (Finset (Fin 6)) :=
  -- 0..4: star(5) = {0,5}, {1,5}, {2,5}, {3,5}, {4,5}
  -- 5..6: T1={0,1,2}, T2={0,3,4}
  -- 7..10: K_{2,2} = e13={1,3}, e14={1,4}, e23={2,3}, e24={2,4}
  [{0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 3, 4}, {1, 3}, {1, 4}, {2, 3}, {2, 4}]

private theorem sp5Lines_get_inj :
    ∀ a b : Fin sp5Lines.length, sp5Lines.get a = sp5Lines.get b → a = b := by
  decide

private theorem sp5_pair_outside :
    ∀ u v : Fin 6, u ≠ v →
      ¬ ({u, v} ⊆ ({0, 1, 2} : Finset (Fin 6))) →
      ¬ ({u, v} ⊆ ({0, 3, 4} : Finset (Fin 6))) →
      ({u, v} : Finset (Fin 6)) ∈ sp5Lines := by
  decide

private def sp5ColsList (idx : Fin 7) : List (Fin 6) :=
  match idx with
  | 0 => [0, 1, 2, 3, 4,  3, 1,  2, 0, 0, 5] -- p2=e14 ∧ p4=e23
  | 1 => [0, 1, 2, 3, 4,  3, 1,  5, 2, 4, 0] -- p0≠e24, p2≠e14, p4≠e23
  | 2 => [0, 1, 2, 3, 4,  3, 1,  4, 2, 5, 0] -- p0≠e24, p2≠e14, p4=e23
  | 3 => [0, 1, 2, 3, 4,  3, 1,  2, 5, 4, 0] -- p0≠e24, p2=e14, p4≠e23
  | 4 => [0, 1, 2, 3, 4,  3, 1,  0, 2, 4, 5] -- p0=e24, p2≠e14, p4≠e23
  | 5 => [0, 1, 2, 3, 4,  3, 1,  4, 2, 0, 5] -- p0=e24, p2≠e14, p4=e23
  | 6 => [0, 1, 2, 3, 4,  3, 1,  2, 0, 4, 5] -- p0=e24, p2=e14, p4≠e23

private def sp5Cols (idx : Fin 7) (i : Fin sp5Lines.length) : Fin 6 :=
  (sp5ColsList idx).getD i.val 0

private theorem sp5Cols_disj :
    ∀ idx : Fin 7, ∀ i j : Fin sp5Lines.length, i ≠ j → sp5Cols idx i = sp5Cols idx j →
      Disjoint (sp5Lines.get i) (sp5Lines.get j) := by
  intro idx; fin_cases idx <;> decide

private theorem sp5Cols_same (idx : Fin 7) :
    ∀ i j : Fin sp5Lines.length, i.val < j.val → sp5Cols idx i = sp5Cols idx j →
      (i.val = 1 ∧ j.val = 6) ∨ (i.val = 3 ∧ j.val = 5) ∨
      match idx with
      | 0 => (i.val = 0 ∧ j.val = 8) ∨ (i.val = 0 ∧ j.val = 9) ∨ (i.val = 2 ∧ j.val = 7) ∨ (i.val = 8 ∧ j.val = 9)
      | 1 => (i.val = 0 ∧ j.val = 10) ∨ (i.val = 2 ∧ j.val = 8) ∨ (i.val = 4 ∧ j.val = 9)
      | 2 => (i.val = 0 ∧ j.val = 10) ∨ (i.val = 2 ∧ j.val = 8) ∨ (i.val = 4 ∧ j.val = 7)
      | 3 => (i.val = 0 ∧ j.val = 10) ∨ (i.val = 2 ∧ j.val = 7) ∨ (i.val = 4 ∧ j.val = 9)
      | 4 => (i.val = 0 ∧ j.val = 7) ∨ (i.val = 2 ∧ j.val = 8) ∨ (i.val = 4 ∧ j.val = 9)
      | 5 => (i.val = 0 ∧ j.val = 9) ∨ (i.val = 2 ∧ j.val = 8) ∨ (i.val = 4 ∧ j.val = 7)
      | 6 => (i.val = 0 ∧ j.val = 8) ∨ (i.val = 2 ∧ j.val = 7) ∨ (i.val = 4 ∧ j.val = 9) := by
  fin_cases idx <;> decide

private theorem sp6_two_triples_norm_colorable
    {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    (hT1 : ({0, 1, 2} : Finset (Fin 6)) ∈ S)
    (hT2 : ({0, 3, 4} : Finset (Fin 6)) ∈ S)
    (hno3 : ∀ M ∈ S, M ≠ {0, 1, 2} → M ≠ {0, 3, 4} → M.card = 2)
    (anc : Finset (Fin 6) → Option (Fin 6))
    (hanc_card : ∀ k : Fin 6, (S.filter (fun M => anc M = some k)).card ≤ 2)
    (hanc_disj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N)
    (hno_16 : ({1, 5} : Finset (Fin 6)) ∈ S → ∀ k, ¬ (anc {1, 5} = some k ∧ anc {0, 3, 4} = some k))
    (hno_35 : ({3, 5} : Finset (Fin 6)) ∈ S → ∀ k, ¬ (anc {3, 5} = some k ∧ anc {0, 1, 2} = some k)) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  have hS_sub : ∀ M ∈ S, M ∈ sp5Lines := by
    intro M hM
    by_cases h1 : M = {0, 1, 2}; · rw [h1]; decide
    by_cases h2 : M = {0, 3, 4}; · rw [h2]; decide
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 (hno3 M hM h1 h2)
    have hnot : ∀ T ∈ S, ({u, v} : Finset (Fin 6)) ≠ T → ¬ ({u, v} ⊆ T) := fun T hTS hMT hsub =>
      hMT (ls6_eq hS hM hTS huv (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
        (hsub (mem_insert_self _ _)) (hsub (mem_insert_of_mem (mem_singleton_self _))))
    exact sp5_pair_outside u v huv (hnot _ hT1 h1) (hnot _ hT2 h2)
  let paired (i j : Fin sp5Lines.length) : Prop :=
    sp5Lines.get i ∈ S ∧ sp5Lines.get j ∈ S ∧
      ∃ k, anc (sp5Lines.get i) = some k ∧ anc (sp5Lines.get j) = some k
  have hstar_excl : ∀ (a b c : Fin sp5Lines.length), a ≠ b →
      (5 : Fin 6) ∈ sp5Lines.get a → (5 : Fin 6) ∈ sp5Lines.get b →
      paired a c → paired b c → False := fun a b c hab h5a h5b h1 h2 =>
    not_both_anc_with_five anc hanc_disj h1.1 h2.1
      (fun h => hab (sp5Lines_get_inj a b h)) h5a h5b h1.2.2 h2.2.2
  have hpart_excl : ∀ (a b c : Fin sp5Lines.length), a ≠ b → a ≠ c → b ≠ c →
      paired a b → paired a c → False := fun a b c hab hac hbc h1 h2 =>
    not_two_anc_partners anc hanc_card h1.1 h1.2.1 h2.2.1
      (fun h => hab (sp5Lines_get_inj a b h))
      (fun h => hac (sp5Lines_get_inj a c h))
      (fun h => hbc (sp5Lines_get_inj b c h))
      h1.2.2 h2.2.2
  let i0 : Fin sp5Lines.length := ⟨0, by decide⟩
  let i1 : Fin sp5Lines.length := ⟨1, by decide⟩
  let i2 : Fin sp5Lines.length := ⟨2, by decide⟩
  let i3 : Fin sp5Lines.length := ⟨3, by decide⟩
  let i4 : Fin sp5Lines.length := ⟨4, by decide⟩
  let i5 : Fin sp5Lines.length := ⟨5, by decide⟩
  let i6 : Fin sp5Lines.length := ⟨6, by decide⟩
  let i7 : Fin sp5Lines.length := ⟨7, by decide⟩
  let i8 : Fin sp5Lines.length := ⟨8, by decide⟩
  let i9 : Fin sp5Lines.length := ⟨9, by decide⟩
  let i10 : Fin sp5Lines.length := ⟨10, by decide⟩
  have hkill_fixed : ∀ i j : Fin sp5Lines.length, paired i j →
      (i.val = 1 ∧ j.val = 6) ∨ (i.val = 3 ∧ j.val = 5) → False := by
    intro i j hp h
    rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have : i = i1 := Fin.ext hi; have : j = i6 := Fin.ext hj; subst_vars
      obtain ⟨k, hk1, hk2⟩ := hp.2.2; exact hno_16 hp.1 k ⟨hk1, hk2⟩
    · have : i = i3 := Fin.ext hi; have : j = i5 := Fin.ext hj; subst_vars
      obtain ⟨k, hk1, hk2⟩ := hp.2.2; exact hno_35 hp.1 k ⟨hk1, hk2⟩
  by_cases h28 : paired i2 i8
  · by_cases h49 : paired i4 i9
    · -- idx 0: p2=e14 ∧ p4=e23 → (e13, e14, e23, e24) = (2, 0, 0, 5)
      refine color_of_line_list anc sp5Lines hS_sub (sp5Cols 0) (sp5Cols_disj 0) ?_
      intro i j hlt hc hiS hjS k hk
      have hpair : paired i j := ⟨hiS, hjS, k, hk⟩
      rcases sp5Cols_same 0 i j hlt hc with h | h | h
      · exact hkill_fixed i j hpair (Or.inl h)
      · exact hkill_fixed i j hpair (Or.inr h)
      · rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
        · have : i = i0 := Fin.ext hi; have : j = i8 := Fin.ext hj; subst_vars
          exact hstar_excl i0 i2 i8 (by decide) (by decide) (by decide) hpair h28
        · have : i = i0 := Fin.ext hi; have : j = i9 := Fin.ext hj; subst_vars
          exact hstar_excl i0 i4 i9 (by decide) (by decide) (by decide) hpair h49
        · have : i = i2 := Fin.ext hi; have : j = i7 := Fin.ext hj; subst_vars
          exact hpart_excl i2 i7 i8 (by decide) (by decide) (by decide) hpair h28
        · have : i = i8 := Fin.ext hi; have : j = i9 := Fin.ext hj; subst_vars
          -- anc e14 = anc s2 én anc e23 = anc s4 → als anc e14 = anc e23 dan anc s2 = anc s4, onmogelijk!
          obtain ⟨k1, hk2, hk8⟩ := h28.2.2
          obtain ⟨k2, hk4, hk9⟩ := h49.2.2
          have h1 : k = k1 := Option.some.inj (hk.1.symm.trans hk8)
          have h2 : k = k2 := Option.some.inj (hk.2.symm.trans hk9)
          subst h1
          exact disjoint_left.1 (hanc_disj _ h28.1 _ h49.1 (by decide) k hk2 (h2 ▸ hk4))
            (by decide : (5 : Fin 6) ∈ sp5Lines.get i2) (by decide : (5 : Fin 6) ∈ sp5Lines.get i4)
    · by_cases h010 : paired i0 i10
      · -- idx 6: p0=e24, p2=e14, p4≠e23
        refine color_of_line_list anc sp5Lines hS_sub (sp5Cols 6) (sp5Cols_disj 6) ?_
        intro i j hlt hc hiS hjS k hk
        have hpair : paired i j := ⟨hiS, hjS, k, hk⟩
        rcases sp5Cols_same 6 i j hlt hc with h | h | h
        · exact hkill_fixed i j hpair (Or.inl h)
        · exact hkill_fixed i j hpair (Or.inr h)
        · rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
          · have : i = i0 := Fin.ext hi; have : j = i8 := Fin.ext hj; subst_vars
            exact hstar_excl i0 i2 i8 (by decide) (by decide) (by decide) hpair h28
          · have : i = i2 := Fin.ext hi; have : j = i7 := Fin.ext hj; subst_vars
            exact hpart_excl i2 i7 i8 (by decide) (by decide) (by decide) hpair h28
          · have : i = i4 := Fin.ext hi; have : j = i9 := Fin.ext hj; subst_vars
            exact h49 hpair
      · -- idx 3: p0≠e24, p2=e14, p4≠e23
        refine color_of_line_list anc sp5Lines hS_sub (sp5Cols 3) (sp5Cols_disj 3) ?_
        intro i j hlt hc hiS hjS k hk
        have hpair : paired i j := ⟨hiS, hjS, k, hk⟩
        rcases sp5Cols_same 3 i j hlt hc with h | h | h
        · exact hkill_fixed i j hpair (Or.inl h)
        · exact hkill_fixed i j hpair (Or.inr h)
        · rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
          · have : i = i0 := Fin.ext hi; have : j = i10 := Fin.ext hj; subst_vars
            exact h010 hpair
          · have : i = i2 := Fin.ext hi; have : j = i7 := Fin.ext hj; subst_vars
            exact hpart_excl i2 i7 i8 (by decide) (by decide) (by decide) hpair h28
          · have : i = i4 := Fin.ext hi; have : j = i9 := Fin.ext hj; subst_vars
            exact h49 hpair
  · by_cases h49 : paired i4 i9
    · by_cases h010 : paired i0 i10
      · -- idx 5: p0=e24, p2≠e14, p4=e23
        refine color_of_line_list anc sp5Lines hS_sub (sp5Cols 5) (sp5Cols_disj 5) ?_
        intro i j hlt hc hiS hjS k hk
        have hpair : paired i j := ⟨hiS, hjS, k, hk⟩
        rcases sp5Cols_same 5 i j hlt hc with h | h | h
        · exact hkill_fixed i j hpair (Or.inl h)
        · exact hkill_fixed i j hpair (Or.inr h)
        · rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
          · have : i = i0 := Fin.ext hi; have : j = i9 := Fin.ext hj; subst_vars
            exact hstar_excl i0 i4 i9 (by decide) (by decide) (by decide) hpair h49
          · have : i = i2 := Fin.ext hi; have : j = i8 := Fin.ext hj; subst_vars
            exact h28 hpair
          · have : i = i4 := Fin.ext hi; have : j = i7 := Fin.ext hj; subst_vars
            exact hpart_excl i4 i7 i9 (by decide) (by decide) (by decide) hpair h49
      · -- idx 2: p0≠e24, p2≠e14, p4=e23
        refine color_of_line_list anc sp5Lines hS_sub (sp5Cols 2) (sp5Cols_disj 2) ?_
        intro i j hlt hc hiS hjS k hk
        have hpair : paired i j := ⟨hiS, hjS, k, hk⟩
        rcases sp5Cols_same 2 i j hlt hc with h | h | h
        · exact hkill_fixed i j hpair (Or.inl h)
        · exact hkill_fixed i j hpair (Or.inr h)
        · rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
          · have : i = i0 := Fin.ext hi; have : j = i10 := Fin.ext hj; subst_vars
            exact h010 hpair
          · have : i = i2 := Fin.ext hi; have : j = i8 := Fin.ext hj; subst_vars
            exact h28 hpair
          · have : i = i4 := Fin.ext hi; have : j = i7 := Fin.ext hj; subst_vars
            exact hpart_excl i4 i7 i9 (by decide) (by decide) (by decide) hpair h49
    · by_cases h010 : paired i0 i10
      · -- idx 4: p0=e24, p2≠e14, p4≠e23
        refine color_of_line_list anc sp5Lines hS_sub (sp5Cols 4) (sp5Cols_disj 4) ?_
        intro i j hlt hc hiS hjS k hk
        have hpair : paired i j := ⟨hiS, hjS, k, hk⟩
        rcases sp5Cols_same 4 i j hlt hc with h | h | h
        · exact hkill_fixed i j hpair (Or.inl h)
        · exact hkill_fixed i j hpair (Or.inr h)
        · rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
          · have : i = i0 := Fin.ext hi; have : j = i7 := Fin.ext hj; subst_vars
            exact hpart_excl i0 i7 i10 (by decide) (by decide) (by decide) hpair h010
          · have : i = i2 := Fin.ext hi; have : j = i8 := Fin.ext hj; subst_vars
            exact h28 hpair
          · have : i = i4 := Fin.ext hi; have : j = i9 := Fin.ext hj; subst_vars
            exact h49 hpair
      · -- idx 1: p0≠e24, p2≠e14, p4≠e23
        refine color_of_line_list anc sp5Lines hS_sub (sp5Cols 1) (sp5Cols_disj 1) ?_
        intro i j hlt hc hiS hjS k hk
        have hpair : paired i j := ⟨hiS, hjS, k, hk⟩
        rcases sp5Cols_same 1 i j hlt hc with h | h | h
        · exact hkill_fixed i j hpair (Or.inl h)
        · exact hkill_fixed i j hpair (Or.inr h)
        · rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
          · have : i = i0 := Fin.ext hi; have : j = i10 := Fin.ext hj; subst_vars
            exact h010 hpair
          · have : i = i2 := Fin.ext hi; have : j = i8 := Fin.ext hj; subst_vars
            exact h28 hpair
          · have : i = i4 := Fin.ext hi; have : j = i9 := Fin.ext hj; subst_vars
            exact h49 hpair

theorem sp6_two_triples_colorable
    {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    (hT1 : ({0, 1, 2} : Finset (Fin 6)) ∈ S)
    (hT2 : ({0, 3, 4} : Finset (Fin 6)) ∈ S)
    (hno3 : ∀ M ∈ S, M ≠ {0, 1, 2} → M ≠ {0, 3, 4} → M.card = 2)
    (anc : Finset (Fin 6) → Option (Fin 6))
    (hanc_card : ∀ k : Fin 6, (S.filter (fun M => anc M = some k)).card ≤ 2)
    (hanc_disj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  classical
  -- Kies swaps σ1 ∈ {1, swap 1 2} en σ2 ∈ {1, swap 3 4} om (1,5)↔T2 en (3,5)↔T1 vrij te maken!
  let p1 : Prop := ({1, 5} : Finset (Fin 6)) ∈ S ∧ ∃ k, anc {1, 5} = some k ∧ anc {0, 3, 4} = some k
  let p3 : Prop := ({3, 5} : Finset (Fin 6)) ∈ S ∧ ∃ k, anc {3, 5} = some k ∧ anc {0, 1, 2} = some k
  let σ1 : Equiv.Perm (Fin 6) := if p1 then Equiv.swap 1 2 else Equiv.refl (Fin 6)
  let σ2 : Equiv.Perm (Fin 6) := if p3 then Equiv.swap 3 4 else Equiv.refl (Fin 6)
  let π : Equiv.Perm (Fin 6) := σ1.trans σ2
  have hπT1 : ({0, 1, 2} : Finset (Fin 6)).map π.toEmbedding = {0, 1, 2} := by
    dsimp only [π, σ1, σ2]; split_ifs <;> decide
  have hπT2 : ({0, 3, 4} : Finset (Fin 6)).map π.toEmbedding = {0, 3, 4} := by
    dsimp only [π, σ1, σ2]; split_ifs <;> decide
  have hπT1_symm : ({0, 1, 2} : Finset (Fin 6)).map π.symm.toEmbedding = {0, 1, 2} := by
    dsimp only [π, σ1, σ2]; split_ifs <;> decide
  have hπT2_symm : ({0, 3, 4} : Finset (Fin 6)).map π.symm.toEmbedding = {0, 3, 4} := by
    dsimp only [π, σ1, σ2]; split_ifs <;> decide
  apply six_col_of_perm anc π
  refine sp6_two_triples_norm_colorable (ls6_map_equiv hS π)
    (hπT1 ▸ mem_image.2 ⟨{0, 1, 2}, hT1, rfl⟩)
    (hπT2 ▸ mem_image.2 ⟨{0, 3, 4}, hT2, rfl⟩)
    ?_ (fun M' => anc (M'.map π.symm.toEmbedding))
    (anc_card_perm anc hanc_card π) (anc_disj_perm anc hanc_disj π) ?_ ?_
  · intro M' hM' hne1 hne2
    obtain ⟨M, hM, rfl⟩ := mem_image.1 hM'
    rw [card_map]
    exact hno3 M hM (fun h => hne1 (h ▸ hπT1)) (fun h => hne2 (h ▸ hπT2))
  · intro h15 k ⟨hk1, hk2⟩
    rw [hπT2_symm] at hk2
    have hpre : ({1, 5} : Finset (Fin 6)).map π.symm.toEmbedding ∈ S := by
      obtain ⟨M, hMS, hMeq⟩ := mem_image.1 h15
      have : M = ({1, 5} : Finset (Fin 6)).map π.symm.toEmbedding := by
        rw [← hMeq]; ext z; simp
      exact this ▸ hMS
    by_cases hp1 : p1
    · have h25 : ({1, 5} : Finset (Fin 6)).map π.symm.toEmbedding = {2, 5} := by
        dsimp only [π, σ1, σ2]; simp only [hp1, ite_true]; split_ifs <;> decide
      rw [h25] at hpre hk1
      exact not_both_anc_with_five anc hanc_disj hp1.1 hpre (by decide) (by decide) (by decide)
        hp1.2 ⟨k, hk1, hk2⟩
    · have h15' : ({1, 5} : Finset (Fin 6)).map π.symm.toEmbedding = {1, 5} := by
        dsimp only [π, σ1, σ2]; simp only [hp1, ite_false]; split_ifs <;> decide
      rw [h15'] at hpre hk1
      exact hp1 ⟨hpre, k, hk1, hk2⟩
  · intro h35 k ⟨hk1, hk2⟩
    rw [hπT1_symm] at hk2
    have hpre : ({3, 5} : Finset (Fin 6)).map π.symm.toEmbedding ∈ S := by
      obtain ⟨M, hMS, hMeq⟩ := mem_image.1 h35
      have : M = ({3, 5} : Finset (Fin 6)).map π.symm.toEmbedding := by
        rw [← hMeq]; ext z; simp
      exact this ▸ hMS
    by_cases hp3 : p3
    · have h45 : ({3, 5} : Finset (Fin 6)).map π.symm.toEmbedding = {4, 5} := by
        dsimp only [π, σ1, σ2]; simp only [hp3, ite_true]; split_ifs <;> decide
      rw [h45] at hpre hk1
      exact not_both_anc_with_five anc hanc_disj hp3.1 hpre (by decide) (by decide) (by decide)
        hp3.2 ⟨k, hk1, hk2⟩
    · have h35' : ({3, 5} : Finset (Fin 6)).map π.symm.toEmbedding = {3, 5} := by
        dsimp only [π, σ1, σ2]; simp only [hp3, ite_false]; split_ifs <;> decide
      rw [h35'] at hpre hk1
      exact hp3 ⟨hpre, k, hk1, hk2⟩

/-! ## 6. Permutatie-normalisatie en de algemene stelling `space6_r2_six_colorable` -/

/-- Voor disjuncte deelverzamelingen `K, A` en `K, B` van `Fin 6` met `|A| = |B|` bestaat een
permutatie `π` van `Fin 6` die elk element van `K` vast laat en `A` op `B` afbeeldt. -/
private theorem exists_perm_fixing (K A B : Finset (Fin 6))
    (hKA : Disjoint K A) (hKB : Disjoint K B) (hAB : A.card = B.card) :
    ∃ π : Equiv.Perm (Fin 6), (∀ x ∈ K, π x = x) ∧ A.map π.toEmbedding = B := by
  classical
  let CA : Finset (Fin 6) := univ \ (K ∪ A)
  let CB : Finset (Fin 6) := univ \ (K ∪ B)
  have hCcard : CA.card = CB.card := by
    simp only [CA, CB, card_sdiff_of_subset (subset_univ _), card_union_of_disjoint hKA,
      card_union_of_disjoint hKB, hAB]
  let eA : A ≃ B := A.equivFin.trans ((finCongr hAB).trans B.equivFin.symm)
  let eC : CA ≃ CB := CA.equivFin.trans ((finCongr hCcard).trans CB.equivFin.symm)
  let f : Fin 6 → Fin 6 := fun x =>
    if hK : x ∈ K then x
    else if hA : x ∈ A then (eA ⟨x, hA⟩).val
    else (eC ⟨x, mem_sdiff.2 ⟨mem_univ _, by simp [hK, hA]⟩⟩).val
  let g : Fin 6 → Fin 6 := fun y =>
    if hK : y ∈ K then y
    else if hB : y ∈ B then (eA.symm ⟨y, hB⟩).val
    else (eC.symm ⟨y, mem_sdiff.2 ⟨mem_univ _, by simp [hK, hB]⟩⟩).val
  have hfg : ∀ x : Fin 6, g (f x) = x := by
    intro x
    by_cases hK : x ∈ K
    · simp only [f, g, dite_eq_left hK]
    · by_cases hA : x ∈ A
      · have hyB : (eA ⟨x, hA⟩).val ∈ B := (eA ⟨x, hA⟩).property
        have hyK : (eA ⟨x, hA⟩).val ∉ K := fun h => disjoint_left.1 hKB h hyB
        simp only [f, dite_eq_right hK, dite_eq_left hA, g, dite_eq_right hyK, dite_eq_left hyB,
          Subtype.coe_eta, Equiv.symm_apply_apply]
      · have hxCA : x ∈ CA := mem_sdiff.2 ⟨mem_univ _, by simp [hK, hA]⟩
        have hyCB : (eC ⟨x, hxCA⟩).val ∈ CB := (eC ⟨x, hxCA⟩).property
        have hynot : (eC ⟨x, hxCA⟩).val ∉ K ∪ B := (mem_sdiff.1 hyCB).2
        have hyK : (eC ⟨x, hxCA⟩).val ∉ K := fun h => hynot (mem_union_left _ h)
        have hyB : (eC ⟨x, hxCA⟩).val ∉ B := fun h => hynot (mem_union_right _ h)
        simp only [f, dite_eq_right hK, dite_eq_right hA, g, dite_eq_right hyK, dite_eq_right hyB,
          Subtype.coe_eta, Equiv.symm_apply_apply]
  have hgf : ∀ y : Fin 6, f (g y) = y := by
    intro y
    by_cases hK : y ∈ K
    · simp only [g, f, dite_eq_left hK]
    · by_cases hB : y ∈ B
      · have hxA : (eA.symm ⟨y, hB⟩).val ∈ A := (eA.symm ⟨y, hB⟩).property
        have hxK : (eA.symm ⟨y, hB⟩).val ∉ K := fun h => disjoint_left.1 hKA h hxA
        simp only [g, dite_eq_right hK, dite_eq_left hB, f, dite_eq_right hxK, dite_eq_left hxA,
          Subtype.coe_eta, Equiv.apply_symm_apply]
      · have hyCB : y ∈ CB := mem_sdiff.2 ⟨mem_univ _, by simp [hK, hB]⟩
        have hxCA : (eC.symm ⟨y, hyCB⟩).val ∈ CA := (eC.symm ⟨y, hyCB⟩).property
        have hxnot : (eC.symm ⟨y, hyCB⟩).val ∉ K ∪ A := (mem_sdiff.1 hxCA).2
        have hxK : (eC.symm ⟨y, hyCB⟩).val ∉ K := fun h => hxnot (mem_union_left _ h)
        have hxA : (eC.symm ⟨y, hyCB⟩).val ∉ A := fun h => hxnot (mem_union_right _ h)
        simp only [g, dite_eq_right hK, dite_eq_right hB, f, dite_eq_right hxK, dite_eq_right hxA,
          Subtype.coe_eta, Equiv.apply_symm_apply]
  let π : Equiv.Perm (Fin 6) := ⟨f, g, hfg, hgf⟩
  refine ⟨π, fun x hx => by simp only [π, Equiv.coe_fn_mk, f, dite_eq_left hx], ?_⟩
  ext y; simp only [mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hxA, rfl⟩
    have hxK : x ∉ K := fun h => disjoint_left.1 hKA h hxA
    simp only [π, Equiv.coe_fn_mk, f, dite_eq_right hxK, dite_eq_left hxA]
    exact (eA ⟨x, hxA⟩).property
  · intro hyB
    refine ⟨g y, ?_, hgf y⟩
    have hyK : y ∉ K := fun h => disjoint_left.1 hKB h hyB
    simp only [g, dite_eq_right hyK, dite_eq_left hyB]
    exact (eA.symm ⟨y, hyB⟩).property

private theorem fin6_not45 :
    ∀ x : Fin 6, ¬ (x = 4 ∨ x = 5) → x ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := by decide

private theorem fin6_not_mem45 :
    ∀ x : Fin 6, x ∉ ({4, 5} : Finset (Fin 6)) → x ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := by decide

private theorem fin6_not012 :
    ∀ x : Fin 6, x ∉ ({0, 1, 2} : Finset (Fin 6)) → x ∈ ({3, 4, 5} : Finset (Fin 6)) := by decide

private theorem fin6_ne05 :
    ∀ z : Fin 6, z ≠ 0 → z ≠ 5 →
      z ∈ ({1, 2} : Finset (Fin 6)) ∨ z ∈ ({3, 4} : Finset (Fin 6)) := by decide

private theorem fin6_ne5 :
    ∀ x : Fin 6, x ≠ 5 → x ∈ ({0, 1, 2} ∪ {0, 3, 4} : Finset (Fin 6)) := by decide

private theorem fin6_ne0 :
    ∀ x : Fin 6, x ≠ 0 →
      x ∈ ({1, 2} : Finset (Fin 6)) ∨ x ∈ ({3, 4} : Finset (Fin 6)) ∨ x = 5 := by decide

/-- Hoofdstelling: elke 6-punts lineaire ruimte met `r ≤ 2` ankers is geldig 6-kleurbaar. -/
theorem space6_r2_six_colorable {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    (anc : Finset (Fin 6) → Option (Fin 6))
    (hanc_card : ∀ k : Fin 6, (S.filter (fun M => anc M = some k)).card ≤ 2)
    (hanc_disj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  classical
  -- Geval 1: lijn van grootte 5
  by_cases h5 : ∃ T ∈ S, T.card = 5
  · obtain ⟨T, hTS, hT5⟩ := h5
    obtain ⟨c, hc⟩ := ls6_card5_colorable hS hTS hT5
    exact ⟨c, fun M hM N hN hne _ => hc M hM N hN hne⟩
  -- Geval 2: lijn van grootte 4
  by_cases h4 : ∃ T ∈ S, T.card = 4
  · obtain ⟨T, hTS, hT4⟩ := h4
    obtain ⟨π, _, hπT⟩ := exists_perm_fixing ∅ T {0, 1, 2, 3}
      (disjoint_empty_left _) (disjoint_empty_left _) (by rw [hT4]; decide)
    apply six_col_of_perm anc π
    let S' := S.image (fun M => M.map π.toEmbedding)
    let anc' := fun M' : Finset (Fin 6) => anc (M'.map π.symm.toEmbedding)
    have hS' : LinearSpace6 S' := ls6_map_equiv hS π
    have hT' : ({0, 1, 2, 3} : Finset (Fin 6)) ∈ S' := hπT ▸ mem_image.2 ⟨T, hTS, rfl⟩
    have hac' := anc_card_perm anc hanc_card π
    have had' := anc_disj_perm anc hanc_disj π
    obtain ⟨L45, hL45S, h4L, h5L⟩ := hS'.covers 4 5 (by decide)
    have hL45_ne : L45 ≠ {0, 1, 2, 3} := fun h => by rw [h] at h4L; simp at h4L
    have hL45_inter : (L45 ∩ {0, 1, 2, 3}).card ≤ 1 := hS'.linear L45 hL45S _ hT' hL45_ne
    have hL45_card_le : L45.card ≤ 3 := by
      have hsub : L45 ⊆ (L45 ∩ {0, 1, 2, 3}) ∪ {4, 5} := fun x hx => by
        by_cases hx45 : x = 4 ∨ x = 5
        · exact mem_union_right _ (by rcases hx45 with rfl | rfl <;> simp)
        · exact mem_union_left _ (mem_inter.2 ⟨hx, fin6_not45 x hx45⟩)
      have := (card_le_card hsub).trans (card_union_le _ _)
      have h2 : ({4, 5} : Finset (Fin 6)).card = 2 := by decide
      omega
    have hL45_ge : 2 ≤ L45.card := hS'.size_ge L45 hL45S
    by_cases hL2 : L45.card = 2
    · have hEq45 : L45 = {4, 5} :=
        (eq_of_subset_of_card_le (fun z hz => by
          rcases mem_insert.1 hz with rfl | hz
          · exact h4L
          · rw [mem_singleton.1 hz]; exact h5L) (by rw [hL2]; decide)).symm
      exact sp6_quad_pair_colorable hS' hT' (hEq45 ▸ hL45S) anc' hac' had'
    · have hL3 : L45.card = 3 := by omega
      have hhitT : (L45 ∩ {0, 1, 2, 3}).card = 1 := by
        have hsub : L45 \ {4, 5} ⊆ L45 ∩ {0, 1, 2, 3} := fun x hx => by
          obtain ⟨hxL, hx45⟩ := mem_sdiff.1 hx
          exact mem_inter.2 ⟨hxL, fin6_not_mem45 x hx45⟩
        have h45sub : ({4, 5} : Finset (Fin 6)) ⊆ L45 := fun z hz => by
          rcases mem_insert.1 hz with rfl | hz
          · exact h4L
          · rw [mem_singleton.1 hz]; exact h5L
        have hge : 1 ≤ (L45 ∩ {0, 1, 2, 3}).card := by
          have := card_le_card hsub
          rw [card_sdiff_of_subset h45sub, hL3] at this
          have h2 : ({4, 5} : Finset (Fin 6)).card = 2 := by decide
          omega
        omega
      obtain ⟨p, hpEq⟩ := card_eq_one.1 hhitT
      have hp_mem : p ∈ L45 ∩ {0, 1, 2, 3} := hpEq ▸ mem_singleton_self p
      have hpL : p ∈ L45 := (mem_inter.1 hp_mem).1
      have hpT : p ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := (mem_inter.1 hp_mem).2
      have hp4 : p ≠ 4 := fun h => by rw [h] at hpT; simp at hpT
      have hp5 : p ≠ 5 := fun h => by rw [h] at hpT; simp at hpT
      have hL45_eq : L45 = {p, 4, 5} := by
        symm; apply eq_of_subset_of_card_le
        · intro z hz; rcases mem_insert.1 hz with rfl | hz
          · exact hpL
          · rcases mem_insert.1 hz with rfl | hz
            · exact h4L
            · rw [mem_singleton.1 hz]; exact h5L
        · rw [card_insert_of_notMem (by simp [hp4, hp5]), card_pair (by decide), hL3]
      let σ : Equiv.Perm (Fin 6) := Equiv.swap p 0
      have hσT : ({0, 1, 2, 3} : Finset (Fin 6)).map σ.toEmbedding = {0, 1, 2, 3} := by
        have hp03 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by
          rcases mem_insert.1 hpT with rfl | h
          · exact Or.inl rfl
          · rcases mem_insert.1 h with rfl | h
            · exact Or.inr (Or.inl rfl)
            · rcases mem_insert.1 h with rfl | h
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (mem_singleton.1 h)))
        rcases hp03 with rfl | rfl | rfl | rfl <;> decide
      have hσL : ({p, 4, 5} : Finset (Fin 6)).map σ.toEmbedding = {0, 4, 5} := by
        have hp03 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by
          rcases mem_insert.1 hpT with rfl | h
          · exact Or.inl rfl
          · rcases mem_insert.1 h with rfl | h
            · exact Or.inr (Or.inl rfl)
            · rcases mem_insert.1 h with rfl | h
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (mem_singleton.1 h)))
        rcases hp03 with rfl | rfl | rfl | rfl <;> decide
      apply six_col_of_perm anc' σ
      exact sp6_quad_triple_colorable (ls6_map_equiv hS' σ)
        (hσT ▸ mem_image.2 ⟨{0, 1, 2, 3}, hT', rfl⟩)
        (hσL ▸ mem_image.2 ⟨{p, 4, 5}, hL45_eq ▸ hL45S, rfl⟩)
        (fun M' => anc' (M'.map σ.symm.toEmbedding))
        (anc_card_perm anc' hac' σ) (anc_disj_perm anc' had' σ)
  -- Nu geldt ∀ M ∈ S, M.card ≤ 3!
  have hle3 : ∀ M ∈ S, M.card ≤ 3 := fun M hM => by
    have hle := hS.size_le M hM
    have hn5 : M.card ≠ 5 := fun h => h5 ⟨M, hM, h⟩
    have hn4 : M.card ≠ 4 := fun h => h4 ⟨M, hM, h⟩
    omega
  -- Geval 3: geen enkele 3-lijn (K₆)
  by_cases h3 : ∃ T ∈ S, T.card = 3
  swap
  · refine k6_r2_six_colorable (fun M hM => ?_) anc hanc_card hanc_disj
    have hge := hS.size_ge M hM
    have hle := hle3 M hM
    have hn3 : M.card ≠ 3 := fun h => h3 ⟨M, hM, h⟩
    omega
  -- Geval 4: max |M| = 3; normaliseer eerste 3-lijn naar {0, 1, 2}!
  obtain ⟨T, hTS, hT3⟩ := h3
  obtain ⟨π, _, hπT⟩ := exists_perm_fixing ∅ T {0, 1, 2}
    (disjoint_empty_left _) (disjoint_empty_left _) (by rw [hT3]; decide)
  apply six_col_of_perm anc π
  let S1 := S.image (fun M => M.map π.toEmbedding)
  let anc1 := fun M' : Finset (Fin 6) => anc (M'.map π.symm.toEmbedding)
  have hS1 : LinearSpace6 S1 := ls6_map_equiv hS π
  have hT1 : ({0, 1, 2} : Finset (Fin 6)) ∈ S1 := hπT ▸ mem_image.2 ⟨T, hTS, rfl⟩
  have hac1 := anc_card_perm anc hanc_card π
  have had1 := anc_disj_perm anc hanc_disj π
  have hle3_1 : ∀ M ∈ S1, M.card ≤ 3 := by
    intro M' hM'; obtain ⟨M, hM, rfl⟩ := mem_image.1 hM'
    rw [card_map]; exact hle3 M hM
  -- 4A: disjuncte 3-lijn {3, 4, 5} ∈ S1
  by_cases hZ : ({3, 4, 5} : Finset (Fin 6)) ∈ S1
  · exact sp6_two_disj_triples_colorable hS1 hT1 hZ anc1 hac1 had1
  -- 4B: unieke 3-lijn {0, 1, 2}
  by_cases hother : ∃ T2 ∈ S1, T2 ≠ {0, 1, 2} ∧ T2.card = 3
  swap
  · refine sp6_unique_triple_colorable hS1 hT1 (fun M hM hne => ?_) anc1 hac1 had1
    have hge := hS1.size_ge M hM
    have hle := hle3_1 M hM
    have hn3 : M.card ≠ 3 := fun h => hother ⟨M, hM, hne, h⟩
    omega
  -- 4C: tweede 3-lijn T2 ≠ {0, 1, 2}, T2 ≠ {3, 4, 5} → snijdt {0, 1, 2} in uniek punt p!
  obtain ⟨T2, hT2S, hT2ne, hT2c⟩ := hother
  have hT2neZ : T2 ≠ {3, 4, 5} := fun h => hZ (h ▸ hT2S)
  have hT2inter_le : (T2 ∩ {0, 1, 2}).card ≤ 1 := hS1.linear T2 hT2S _ hT1 hT2ne
  have hT2inter_pos : 1 ≤ (T2 ∩ {0, 1, 2}).card := by
    by_contra h0
    have hsub : T2 ⊆ {3, 4, 5} := fun x hx => by
      have hxT : x ∉ ({0, 1, 2} : Finset (Fin 6)) := fun h => by
        have : 0 < (T2 ∩ {0, 1, 2}).card := card_pos.2 ⟨x, mem_inter.2 ⟨hx, h⟩⟩
        omega
      exact fin6_not012 x hxT
    exact hT2neZ (eq_of_subset_of_card_le hsub (by rw [hT2c]; decide))
  obtain ⟨p, hpEq⟩ := card_eq_one.1 (le_antisymm hT2inter_le hT2inter_pos)
  have hp_in : p ∈ T2 ∩ {0, 1, 2} := hpEq ▸ mem_singleton_self p
  have hpT2 : p ∈ T2 := (mem_inter.1 hp_in).1
  have hpT1 : p ∈ ({0, 1, 2} : Finset (Fin 6)) := (mem_inter.1 hp_in).2
  -- Verplaats p → 0 (via swap p 0) en T2 \ {p} → {3, 4} (vast op {0, 1, 2})!
  let σp : Equiv.Perm (Fin 6) := Equiv.swap p 0
  have hσpT1 : ({0, 1, 2} : Finset (Fin 6)).map σp.toEmbedding = {0, 1, 2} := by
    have hp02 : p = 0 ∨ p = 1 ∨ p = 2 := by
      rcases mem_insert.1 hpT1 with rfl | h
      · exact Or.inl rfl
      · rcases mem_insert.1 h with rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (mem_singleton.1 h))
    rcases hp02 with rfl | rfl | rfl <;> decide
  let T2' : Finset (Fin 6) := T2.map σp.toEmbedding
  have h0T2' : (0 : Fin 6) ∈ T2' := by
    rw [mem_map]; exact ⟨p, hpT2, by simp [σp]⟩
  have hT2'c : T2'.card = 3 := by rw [card_map, hT2c]
  have hT2'disj : Disjoint ({0, 1, 2} : Finset (Fin 6)) (T2'.erase 0) := by
    rw [disjoint_left]; intro x hx1 hx2
    obtain ⟨hx0, hxT2'⟩ := mem_erase.1 hx2
    obtain ⟨y, hyT2, rfl⟩ := mem_map.1 hxT2'
    have hyT1 : y ∈ ({0, 1, 2} : Finset (Fin 6)) := by
      have : σp y ∈ ({0, 1, 2} : Finset (Fin 6)).map σp.toEmbedding := hσpT1.symm ▸ hx1
      obtain ⟨z, hz, hzEq⟩ := mem_map.1 this
      exact (σp.injective hzEq) ▸ hz
    have hyp : y = p := mem_singleton.1 (hpEq ▸ mem_inter.2 ⟨hyT2, hyT1⟩)
    exact hx0 (by simp [σp, hyp])
  have herase_card : (T2'.erase 0).card = 2 := by rw [card_erase_of_mem h0T2', hT2'c]
  obtain ⟨τ, hτ_fix, hτ_map⟩ := exists_perm_fixing {0, 1, 2} (T2'.erase 0) {3, 4}
    hT2'disj (by decide) (by rw [herase_card]; decide)
  let π2 : Equiv.Perm (Fin 6) := σp.trans τ
  have hπ2T1 : ({0, 1, 2} : Finset (Fin 6)).map π2.toEmbedding = {0, 1, 2} := by
    have : ({0, 1, 2} : Finset (Fin 6)).map π2.toEmbedding =
        (({0, 1, 2} : Finset (Fin 6)).map σp.toEmbedding).map τ.toEmbedding := by
      ext z; simp [π2]
    rw [this, hσpT1]
    ext z; simp only [mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [hτ_fix x hx]; exact hx
    · intro hz; exact ⟨z, hz, hτ_fix z hz⟩
  have hπ2T2 : T2.map π2.toEmbedding = {0, 3, 4} := by
    have hcomp : T2.map π2.toEmbedding = T2'.map τ.toEmbedding := by
      ext z; simp only [mem_map, Equiv.coe_toEmbedding, π2, T2', Equiv.trans_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨σp a, ⟨a, ha, rfl⟩, rfl⟩
      · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    rw [hcomp, ← insert_erase h0T2', map_insert, Equiv.coe_toEmbedding,
      hτ_fix 0 (by decide), hτ_map]
  apply six_col_of_perm anc1 π2
  let S2 := S1.image (fun M => M.map π2.toEmbedding)
  let anc2 := fun M' : Finset (Fin 6) => anc1 (M'.map π2.symm.toEmbedding)
  have hS2 : LinearSpace6 S2 := ls6_map_equiv hS1 π2
  have hT1_2 : ({0, 1, 2} : Finset (Fin 6)) ∈ S2 := hπ2T1 ▸ mem_image.2 ⟨{0, 1, 2}, hT1, rfl⟩
  have hT2_2 : ({0, 3, 4} : Finset (Fin 6)) ∈ S2 := hπ2T2 ▸ mem_image.2 ⟨T2, hT2S, rfl⟩
  have hac2 := anc_card_perm anc1 hac1 π2
  have had2 := anc_disj_perm anc1 had1 π2
  have hle3_2 : ∀ M ∈ S2, M.card ≤ 3 := by
    intro M' hM'; obtain ⟨M, hM, rfl⟩ := mem_image.1 hM'
    rw [card_map]; exact hle3_1 M hM
  -- Hulplemma: elke 3-lijn in S2 ongelijk aan T1, T2 is {x, y, 5} met x ∈ {1,2}, y ∈ {3,4}!
  have hthird_shape : ∀ M ∈ S2, M ≠ {0, 1, 2} → M ≠ {0, 3, 4} → M.card = 3 →
      ∃ x ∈ ({1, 2} : Finset (Fin 6)), ∃ y ∈ ({3, 4} : Finset (Fin 6)), M = {x, y, 5} := by
    intro M hM hne1 hne2 hM3
    have h0n : (0 : Fin 6) ∉ M := by
      intro h0M
      have h5n : (5 : Fin 6) ∈ M → False := fun _ => by
        -- M heeft 3e punt z ∉ {0, 5}, dus z ∈ {1,2} of {3,4} → snijdt T1 of T2 in 2 punten!
        obtain ⟨z, hzM, hz05⟩ : ∃ z ∈ M, z ≠ 0 ∧ z ≠ 5 := by
          have : (M \ {0, 5}).card ≥ 1 := by
            have := card_sdiff_add_card_inter M {0, 5}
            have hle : (M ∩ {0, 5}).card ≤ ({0, 5} : Finset (Fin 6)).card := card_le_card inter_subset_right
            have h2 : ({0, 5} : Finset (Fin 6)).card = 2 := by decide
            omega
          obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < (M \ {0, 5}).card)
          exact ⟨z, (mem_sdiff.1 hz).1, by
            have h := (mem_sdiff.1 hz).2
            exact ⟨fun e => h (by rw [e]; decide), fun e => h (by rw [e]; decide)⟩⟩
        rcases fin6_ne05 z hz05.1 hz05.2 with hz12 | hz34
        · exact hne1 (ls6_eq hS2 hM hT1_2 hz05.1 hzM h0M (mem_insert_of_mem hz12) (by decide))
        · exact hne2 (ls6_eq hS2 hM hT2_2 hz05.1 hzM h0M (mem_insert_of_mem hz34) (by decide))
      by_cases h5M : (5 : Fin 6) ∈ M
      · exact h5n h5M
      · have hsub : M ⊆ ({0, 1, 2} ∪ {0, 3, 4} : Finset (Fin 6)) := fun x hx =>
          fin6_ne5 x (fun h => h5M (h ▸ hx))
        have h1 : (M ∩ {0, 1, 2}).card ≤ 1 := hS2.linear M hM _ hT1_2 hne1
        have h2 : (M ∩ {0, 3, 4}).card ≤ 1 := hS2.linear M hM _ hT2_2 hne2
        have hu : M ⊆ (M ∩ {0, 1, 2}) ∪ (M ∩ {0, 3, 4}) := fun x hx => by
          rcases mem_union.1 (hsub hx) with h | h
          · exact mem_union_left _ (mem_inter.2 ⟨hx, h⟩)
          · exact mem_union_right _ (mem_inter.2 ⟨hx, h⟩)
        have := (card_le_card hu).trans (card_union_le _ _)
        omega
    have h1 : (M ∩ {0, 1, 2}).card ≤ 1 := hS2.linear M hM _ hT1_2 hne1
    have h2 : (M ∩ {0, 3, 4}).card ≤ 1 := hS2.linear M hM _ hT2_2 hne2
    have hsub : M ⊆ (M ∩ {1, 2}) ∪ (M ∩ {3, 4}) ∪ {5} := fun x hx => by
      rcases fin6_ne0 x (fun h => h0n (h ▸ hx)) with h | h | rfl
      · exact mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨hx, h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.2 ⟨hx, h⟩))
      · exact mem_union_right _ (mem_singleton_self _)
    have hc1 : (M ∩ {1, 2}).card ≤ 1 := (card_le_card (inter_subset_inter_left (by decide : ({1, 2} : Finset (Fin 6)) ⊆ {0, 1, 2}))).trans h1
    have hc2 : (M ∩ {3, 4}).card ≤ 1 := (card_le_card (inter_subset_inter_left (by decide : ({3, 4} : Finset (Fin 6)) ⊆ {0, 3, 4}))).trans h2
    have h5M : (5 : Fin 6) ∈ M := by
      by_contra h5n
      have hsub' : M ⊆ (M ∩ {1, 2}) ∪ (M ∩ {3, 4}) := fun x hx => by
        rcases fin6_ne0 x (fun h => h0n (h ▸ hx)) with h | h | rfl
        · exact mem_union_left _ (mem_inter.2 ⟨hx, h⟩)
        · exact mem_union_right _ (mem_inter.2 ⟨hx, h⟩)
        · exact absurd hx h5n
      have := (card_le_card hsub').trans (card_union_le _ _)
      omega
    have hsum : (M ∩ {1, 2}).card + (M ∩ {3, 4}).card + 1 ≥ 3 := by
      have hle := (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
      simpa [hM3] using hle
    obtain ⟨x, hxEq⟩ := card_eq_one.1 (show (M ∩ {1, 2}).card = 1 by omega)
    obtain ⟨y, hyEq⟩ := card_eq_one.1 (show (M ∩ {3, 4}).card = 1 by omega)
    have hxM : x ∈ M := (mem_inter.1 (hxEq ▸ mem_singleton_self x)).1
    have hx12 : x ∈ ({1, 2} : Finset (Fin 6)) := (mem_inter.1 (hxEq ▸ mem_singleton_self x)).2
    have hyM : y ∈ M := (mem_inter.1 (hyEq ▸ mem_singleton_self y)).1
    have hy34 : y ∈ ({3, 4} : Finset (Fin 6)) := (mem_inter.1 (hyEq ▸ mem_singleton_self y)).2
    have hxy : x ≠ y := fun h => by
      rw [h] at hx12; exact disjoint_left.1 (by decide : Disjoint ({1, 2} : Finset (Fin 6)) {3, 4}) hx12 hy34
    have hx5 : x ≠ 5 := fun h => by rw [h] at hx12; simp at hx12
    have hy5 : y ≠ 5 := fun h => by rw [h] at hy34; simp at hy34
    refine ⟨x, hx12, y, hy34, ?_⟩
    symm; apply eq_of_subset_of_card_le
    · intro z hz; rcases mem_insert.1 hz with rfl | hz
      · exact hxM
      · rcases mem_insert.1 hz with rfl | hz
        · exact hyM
        · rw [mem_singleton.1 hz]; exact h5M
    · rw [card_insert_of_notMem (by simp [hxy, hx5]), card_pair hy5, hM3]
  -- Splits op of er een 3e 3-lijn in S2 bestaat:
  by_cases hthird : ∃ T3 ∈ S2, T3 ≠ {0, 1, 2} ∧ T3 ≠ {0, 3, 4} ∧ T3.card = 3
  swap
  · refine sp6_two_triples_colorable hS2 hT1_2 hT2_2 (fun M hM hne1 hne2 => ?_) anc2 hac2 had2
    have hge := hS2.size_ge M hM
    have hle := hle3_2 M hM
    have hn3 : M.card ≠ 3 := fun h => hthird ⟨M, hM, hne1, hne2, h⟩
    omega
  obtain ⟨T3, hT3S, hT3ne1, hT3ne2, hT3c⟩ := hthird
  obtain ⟨x, hx12, y, hy34, rfl⟩ := hthird_shape T3 hT3S hT3ne1 hT3ne2 hT3c
  -- Normaliseer {x, y, 5} → {1, 3, 5} via swap 1 2 en/of swap 3 4 (beide laten T1, T2 vast!)
  let σx : Equiv.Perm (Fin 6) := if x = 2 then Equiv.swap 1 2 else Equiv.refl (Fin 6)
  let σy : Equiv.Perm (Fin 6) := if y = 4 then Equiv.swap 3 4 else Equiv.refl (Fin 6)
  let π3 : Equiv.Perm (Fin 6) := σx.trans σy
  have hx12' : x = 1 ∨ x = 2 := by
    rcases mem_insert.1 hx12 with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (mem_singleton.1 h)
  have hy34' : y = 3 ∨ y = 4 := by
    rcases mem_insert.1 hy34 with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (mem_singleton.1 h)
  have hπ3T1 : ({0, 1, 2} : Finset (Fin 6)).map π3.toEmbedding = {0, 1, 2} := by
    dsimp only [π3, σx, σy]; rcases hx12' with rfl | rfl <;> rcases hy34' with rfl | rfl <;> decide
  have hπ3T2 : ({0, 3, 4} : Finset (Fin 6)).map π3.toEmbedding = {0, 3, 4} := by
    dsimp only [π3, σx, σy]; rcases hx12' with rfl | rfl <;> rcases hy34' with rfl | rfl <;> decide
  have hπ3T3 : ({x, y, 5} : Finset (Fin 6)).map π3.toEmbedding = {1, 3, 5} := by
    dsimp only [π3, σx, σy]; rcases hx12' with rfl | rfl <;> rcases hy34' with rfl | rfl <;> decide
  apply six_col_of_perm anc2 π3
  let S3 := S2.image (fun M => M.map π3.toEmbedding)
  let anc3 := fun M' : Finset (Fin 6) => anc2 (M'.map π3.symm.toEmbedding)
  have hS3 : LinearSpace6 S3 := ls6_map_equiv hS2 π3
  have hT1_3 : ({0, 1, 2} : Finset (Fin 6)) ∈ S3 := hπ3T1 ▸ mem_image.2 ⟨{0, 1, 2}, hT1_2, rfl⟩
  have hT2_3 : ({0, 3, 4} : Finset (Fin 6)) ∈ S3 := hπ3T2 ▸ mem_image.2 ⟨{0, 3, 4}, hT2_2, rfl⟩
  have hT3_3 : ({1, 3, 5} : Finset (Fin 6)) ∈ S3 := hπ3T3 ▸ mem_image.2 ⟨{x, y, 5}, hT3S, rfl⟩
  have hac3 := anc_card_perm anc2 hac2 π3
  have had3 := anc_disj_perm anc2 had2 π3
  by_cases hT4 : ({2, 4, 5} : Finset (Fin 6)) ∈ S3
  · exact sp6_four_triples_colorable hS3 hT1_3 hT2_3 hT3_3 hT4 anc3 hac3
  · refine sp6_three_triples_colorable hS3 hT1_3 hT2_3 hT3_3 (fun M hM hne1 hne2 hne3 => ?_) anc3 hac3 had3
    have hge := hS3.size_ge M hM
    obtain ⟨M0, hM0, rfl⟩ := mem_image.1 hM
    have hle : (M0.map π3.toEmbedding).card ≤ 3 := by rw [card_map]; exact hle3_2 M0 hM0
    by_contra hne2c
    have hM0c : M0.card = 3 := by rw [card_map] at hle hge hne2c; omega
    have hM0ne1 : M0 ≠ {0, 1, 2} := fun h => hne1 (h ▸ hπ3T1)
    have hM0ne2 : M0 ≠ {0, 3, 4} := fun h => hne2 (h ▸ hπ3T2)
    obtain ⟨x', hx', y', hy', rfl⟩ := hthird_shape M0 hM0 hM0ne1 hM0ne2 hM0c
    -- M = {x', y', 5}.map π3 is ook van de vorm {u, v, 5} met u ∈ {1,2}, v ∈ {3,4}!
    have hx'12 : x' = 1 ∨ x' = 2 := by
      rcases mem_insert.1 hx' with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (mem_singleton.1 h)
    have hy'34 : y' = 3 ∨ y' = 4 := by
      rcases mem_insert.1 hy' with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (mem_singleton.1 h)
    have hM_cases : ({x', y', 5} : Finset (Fin 6)).map π3.toEmbedding = {1, 3, 5} ∨
        ({x', y', 5} : Finset (Fin 6)).map π3.toEmbedding = {1, 4, 5} ∨
        ({x', y', 5} : Finset (Fin 6)).map π3.toEmbedding = {2, 3, 5} ∨
        ({x', y', 5} : Finset (Fin 6)).map π3.toEmbedding = {2, 4, 5} := by
      dsimp only [π3, σx, σy]
      rcases hx12' with rfl | rfl <;> rcases hy34' with rfl | rfl <;>
        rcases hx'12 with rfl | rfl <;> rcases hy'34 with rfl | rfl <;> decide
    rcases hM_cases with h | h | h | h
    · exact hne3 h
    · exact hne3 (ls6_eq hS3 hM hT3_3 (by decide : (1 : Fin 6) ≠ 5)
        (h ▸ by decide) (h ▸ by decide) (by decide) (by decide))
    · exact hne3 (ls6_eq hS3 hM hT3_3 (by decide : (3 : Fin 6) ≠ 5)
        (h ▸ by decide) (h ▸ by decide) (by decide) (by decide))
    · exact hT4 (h ▸ hM)

/-! ## 7. Directe brug naar deelverzamelingen van `Hp F L` op 6 buitenpunten -/

/-- Universele 6-kleuringsbrug voor elke deelverzameling `H ⊆ Hp F L` waarvan elke lijn (ongelijk
aan `L`) met zijn buitendeel in een 6-punts deelverzameling `Y = (univ \ L).erase x₀` ligt en
elk anker `a ∈ L` hoogstens 2 lijnen in `H` draagt.

Werkt uniform voor `|S₆| = 1`, Type 2B (waar `{x₀, u₀, v₀}` een paar in `Y` dekt) en Type 2A,
zonder enige uitsluiting op 6-lijnen in `Y`. -/
theorem hp_sub_r2_six_colorable {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {x₀ : P} (hx₀ : x₀ ∈ univ \ L)
    (H : Finset Line)
    (hH_sub : H ⊆ Hp F L)
    (hH_neL : ∀ M ∈ H, M ≠ L)
    (hH_inY : ∀ M ∈ H, M \ L ⊆ (univ \ L).erase x₀)
    (hH_r2 : ∀ a ∈ L, (H.filter (fun M => a ∈ M)).card ≤ 2) :
    ∃ c : Line → Fin 6,
      ∀ M ∈ H, ∀ N ∈ H, M ≠ N → ¬ Disjoint M N → c M ≠ c N := by
  classical
  let Y : Finset P := (univ \ L).erase x₀
  have hY6 : Y.card = 6 := by
    have hX7 : (univ \ L).card = 7 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h6]
    rw [card_erase_of_mem hx₀, hX7]
  -- Als een lijn in F alle 6 punten van Y bevat, dan heeft H hoogstens 1 lijn!
  by_cases hfull : ∃ M₀ ∈ F, Y ⊆ M₀
  · obtain ⟨M₀, hM₀F, hYM₀⟩ := hfull
    refine ⟨fun _ => 0, ?_⟩
    intro M hM N hN hne _
    have hM2 : 2 ≤ (M \ L).card := by
      have hp := hH_sub hM
      rcases hp_cases hp with h | h | h
      · exact absurd h (hH_neL M hM)
      · exact two_sdiff g (mem_union_left _ h)
      · exact two_sdiff g (mem_union_right _ h)
    have hN2 : 2 ≤ (N \ L).card := by
      have hp := hH_sub hN
      rcases hp_cases hp with h | h | h
      · exact absurd h (hH_neL N hN)
      · exact two_sdiff g (mem_union_left _ h)
      · exact two_sdiff g (mem_union_right _ h)
    have hMF : M ∈ F := (mem_filter.1 (hH_sub hM)).1
    have hNF : N ∈ F := (mem_filter.1 (hH_sub hN)).1
    obtain ⟨u1, hu1, v1, hv1, huv1⟩ := one_lt_card.1 (show 1 < (M \ L).card by omega)
    obtain ⟨u2, hu2, v2, hv2, huv2⟩ := one_lt_card.1 (show 1 < (N \ L).card by omega)
    have hMM0 : M = M₀ := g.eq hMF hM₀F huv1 (mem_sdiff.1 hu1).1 (mem_sdiff.1 hv1).1
      (hYM₀ (hH_inY M hM hu1)) (hYM₀ (hH_inY M hM hv1))
    have hNM0 : N = M₀ := g.eq hNF hM₀F huv2 (mem_sdiff.1 hu2).1 (mem_sdiff.1 hv2).1
      (hYM₀ (hH_inY N hN hu2)) (hYM₀ (hH_inY N hN hv2))
    exact absurd (hMM0.trans hNM0.symm) hne
  -- Anders vormt de op Y geïnduceerde lineaire ruimte een `LinearSpace6`!
  let eY : Y ≃ Fin 6 := Y.equivFin.trans (finCongr hY6)
  let eL : L ≃ Fin 6 := L.equivFin.trans (finCongr h6)
  let to6 (A : Finset P) : Finset (Fin 6) :=
    (A ∩ Y).attach.image (fun p => eY ⟨p.val, (mem_inter.1 p.property).2⟩)
  have hto6_card : ∀ A : Finset P, (to6 A).card = (A ∩ Y).card := by
    intro A
    have hinj : Set.InjOn (fun p : {x // x ∈ A ∩ Y} => eY ⟨p.val, (mem_inter.1 p.property).2⟩)
        (A ∩ Y).attach := by
      intro p _ q _ hEq
      have := eY.injective hEq
      exact Subtype.ext (congrArg (fun z : {w // w ∈ Y} => z.val) this)
    rw [card_image_of_injOn hinj, card_attach]
  have hmem_to6 : ∀ (A : Finset P) (y : Fin 6), y ∈ to6 A ↔ (eY.symm y).val ∈ A := by
    intro A y
    simp only [to6, mem_image, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨x, hxAY, rfl⟩
      have : (eY.symm (eY ⟨x, (mem_inter.1 hxAY).2⟩)).val = x := by simp
      rw [this]; exact (mem_inter.1 hxAY).1
    · intro hyA
      refine ⟨(eY.symm y).val, mem_inter.2 ⟨hyA, (eY.symm y).property⟩, ?_⟩
      simp
  have hto6_inter : ∀ A B : Finset P, to6 A ∩ to6 B = to6 (A ∩ B) := by
    intro A B; ext y; simp [hmem_to6]
  have hto6_disj : ∀ A B : Finset P, Disjoint (to6 A) (to6 B) ↔ Disjoint (A ∩ Y) (B ∩ Y) := by
    intro A B
    rw [disjoint_left, disjoint_left]
    constructor
    · intro h x hxA hxB
      have hxY : x ∈ Y := (mem_inter.1 hxA).2
      have h1 : eY ⟨x, hxY⟩ ∈ to6 A := (hmem_to6 A _).2 (by simpa using (mem_inter.1 hxA).1)
      have h2 : eY ⟨x, hxY⟩ ∈ to6 B := (hmem_to6 B _).2 (by simpa using (mem_inter.1 hxB).1)
      exact h h1 h2
    · intro h y hyA hyB
      have h1 : (eY.symm y).val ∈ A ∩ Y := mem_inter.2 ⟨(hmem_to6 A y).1 hyA, (eY.symm y).property⟩
      have h2 : (eY.symm y).val ∈ B ∩ Y := mem_inter.2 ⟨(hmem_to6 B y).1 hyB, (eY.symm y).property⟩
      exact h h1 h2
  let FY : Finset Line := F.filter (fun M => 2 ≤ (M ∩ Y).card)
  let S : Finset (Finset (Fin 6)) := FY.image to6
  have hFY_inj : ∀ M ∈ FY, ∀ N ∈ FY, to6 M = to6 N → M = N := by
    intro M hM N hN hEq
    have hM2 : 2 ≤ (M ∩ Y).card := (mem_filter.1 hM).2
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < (M ∩ Y).card by omega)
    have hu6 : eY ⟨u, (mem_inter.1 hu).2⟩ ∈ to6 N :=
      hEq ▸ (hmem_to6 M _).2 (by simpa using (mem_inter.1 hu).1)
    have hv6 : eY ⟨v, (mem_inter.1 hv).2⟩ ∈ to6 N :=
      hEq ▸ (hmem_to6 M _).2 (by simpa using (mem_inter.1 hv).1)
    have huN : u ∈ N := by simpa using (hmem_to6 N _).1 hu6
    have hvN : v ∈ N := by simpa using (hmem_to6 N _).1 hv6
    exact g.eq (mem_filter.1 hM).1 (mem_filter.1 hN).1 huv (mem_inter.1 hu).1 (mem_inter.1 hv).1 huN hvN
  have hS : LinearSpace6 S := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro A hA; obtain ⟨M, hM, rfl⟩ := mem_image.1 hA
      rw [hto6_card]; exact (mem_filter.1 hM).2
    · intro A hA; obtain ⟨M, hM, rfl⟩ := mem_image.1 hA
      rw [hto6_card]
      have hle : (M ∩ Y).card ≤ Y.card := card_le_card inter_subset_right
      have hlt : (M ∩ Y).card < 6 := by
        by_contra hge
        have hEq : M ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by omega)
        exact hfull ⟨M, (mem_filter.1 hM).1, hEq ▸ inter_subset_left⟩
      omega
    · intro A hA B hB hne
      obtain ⟨M, hM, rfl⟩ := mem_image.1 hA
      obtain ⟨N, hN, rfl⟩ := mem_image.1 hB
      have hMN : M ≠ N := fun h => hne (by rw [h])
      rw [hto6_inter, hto6_card]
      exact (card_le_card inter_subset_left).trans (g.linear M (mem_filter.1 hM).1 N (mem_filter.1 hN).1 hMN)
    · intro u v huv
      let pu := (eY.symm u).val
      let pv := (eY.symm v).val
      have hpne : pu ≠ pv := fun h => huv (by
        have : eY.symm u = eY.symm v := Subtype.ext h
        exact eY.symm.injective this)
      obtain ⟨M, hMF, huM, hvM⟩ := g.complete pu pv hpne
      have hM2 : 2 ≤ (M ∩ Y).card := by
        have hsub : ({pu, pv} : Finset P) ⊆ M ∩ Y := fun z hz => by
          rcases mem_insert.1 hz with rfl | hz
          · exact mem_inter.2 ⟨huM, (eY.symm u).property⟩
          · rw [mem_singleton.1 hz]; exact mem_inter.2 ⟨hvM, (eY.symm v).property⟩
        rw [← card_pair hpne]; exact card_le_card hsub
      exact ⟨to6 M, mem_image.2 ⟨M, mem_filter.2 ⟨hMF, hM2⟩, rfl⟩,
        (hmem_to6 M u).2 huM, (hmem_to6 M v).2 hvM⟩
  -- Elke lijn M ∈ H ligt in FY en heeft M ∩ Y = M \ L!
  have hH_interY : ∀ M ∈ H, M ∩ Y = M \ L := by
    intro M hM; ext z
    simp only [mem_inter, mem_sdiff]
    constructor
    · rintro ⟨hzM, hzY⟩; exact ⟨hzM, (mem_sdiff.1 (mem_of_mem_erase hzY)).2⟩
    · intro hz; exact ⟨hz.1, hH_inY M hM (mem_sdiff.2 hz)⟩
  have hH_FY : ∀ M ∈ H, M ∈ FY := by
    intro M hM
    have hp := hH_sub hM
    have h2 : 2 ≤ (M \ L).card := by
      rcases hp_cases hp with h | h | h
      · exact absurd h (hH_neL M hM)
      · exact two_sdiff g (mem_union_left _ h)
      · exact two_sdiff g (mem_union_right _ h)
    exact mem_filter.2 ⟨(mem_filter.1 hp).1, by rw [hH_interY M hM]; exact h2⟩
  -- Ankerfunctie op S: als A = to6 M met M ∈ H en a ∈ M ∩ L, geef some (eL a), anders none!
  let anc : Finset (Fin 6) → Option (Fin 6) := fun A =>
    if h : ∃ M ∈ H, to6 M = A ∧ ∃ a ∈ L, a ∈ M then
      some (eL ⟨Classical.choose (Classical.choose_spec h).2.2,
        (Classical.choose_spec (Classical.choose_spec h).2.2).1⟩)
    else none
  have hanc_eq : ∀ M ∈ H, ∀ a (haL : a ∈ L), a ∈ M → anc (to6 M) = some (eL ⟨a, haL⟩) := by
    intro M hM a haL haM
    have hex : ∃ M' ∈ H, to6 M' = to6 M ∧ ∃ a' ∈ L, a' ∈ M' := ⟨M, hM, rfl, a, haL, haM⟩
    set M' := Classical.choose hex
    have hM'spec := Classical.choose_spec hex
    have hMM' : M' = M := hFY_inj M' (hH_FY M' hM'spec.1) M (hH_FY M hM) hM'spec.2.1
    set a' := Classical.choose hM'spec.2.2
    have ha'spec := Classical.choose_spec hM'spec.2.2
    have haa' : a' = a := by
      by_contra hne
      exact hH_neL M hM (g.eq (mem_filter.1 (hH_sub hM)).1 hL hne (hMM' ▸ ha'spec.2) haM ha'spec.1 haL)
    simp only [anc, dite_eq_left hex]
    congr 1; exact congrArg eL (Subtype.ext haa')
  have hanc_some : ∀ A ∈ S, ∀ k : Fin 6, anc A = some k →
      ∃ M ∈ H, to6 M = A ∧ (eL.symm k).val ∈ M := by
    intro A _ k hAk
    by_cases hex : ∃ M ∈ H, to6 M = A ∧ ∃ a ∈ L, a ∈ M
    · simp only [anc, dite_eq_left hex, Option.some.injEq] at hAk
      have hk : (eL.symm k).val = Classical.choose (Classical.choose_spec hex).2.2 := by
        rw [← hAk]; simp
      exact ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1,
        hk ▸ (Classical.choose_spec (Classical.choose_spec hex).2.2).2⟩
    · simp only [anc, dite_eq_right hex] at hAk; simp at hAk
  have hanc_card : ∀ k : Fin 6, (S.filter (fun A => anc A = some k)).card ≤ 2 := by
    intro k
    have hsub : S.filter (fun A => anc A = some k) ⊆
        (H.filter (fun M => (eL.symm k).val ∈ M)).image to6 := by
      intro A hA
      obtain ⟨hAS, hAk⟩ := mem_filter.1 hA
      obtain ⟨M, hMH, hMeq, haM⟩ := hanc_some A hAS k hAk
      exact mem_image.2 ⟨M, mem_filter.2 ⟨hMH, haM⟩, hMeq⟩
    exact (card_le_card hsub).trans (card_image_le.trans (hH_r2 _ (eL.symm k).property))
  have hanc_disj : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ∀ k, anc A = some k → anc B = some k → Disjoint A B := by
    intro A hAS B hBS hne k hAk hBk
    obtain ⟨M, hMH, rfl, haM⟩ := hanc_some A hAS k hAk
    obtain ⟨N, hNH, rfl, haN⟩ := hanc_some B hBS k hBk
    have hMN : M ≠ N := fun h => hne (by rw [h])
    rw [hto6_disj, disjoint_left]
    intro x hxM hxN
    have hxa : x ≠ (eL.symm k).val := fun h =>
      (mem_sdiff.1 (mem_of_mem_erase (mem_inter.1 hxM).2)).2 (h ▸ (eL.symm k).property)
    exact hMN (g.eq (mem_filter.1 (hH_sub hMH)).1 (mem_filter.1 (hH_sub hNH)).1 hxa
      (mem_inter.1 hxM).1 haM (mem_inter.1 hxN).1 haN)
  obtain ⟨c6, hc6⟩ := space6_r2_six_colorable hS anc hanc_card hanc_disj
  refine ⟨fun M => c6 (to6 M), ?_⟩
  intro M hM N hN hne hnd
  have hMS : to6 M ∈ S := mem_image.2 ⟨M, hH_FY M hM, rfl⟩
  have hNS : to6 N ∈ S := mem_image.2 ⟨N, hH_FY N hN, rfl⟩
  have hne6 : to6 M ≠ to6 N := fun h => hne (hFY_inj M (hH_FY M hM) N (hH_FY N hN) h)
  apply hc6 (to6 M) hMS (to6 N) hNS hne6
  obtain ⟨p, hpM, hpN⟩ := not_disjoint_iff.1 hnd
  by_cases hpL : p ∈ L
  · right
    exact ⟨eL ⟨p, hpL⟩, hanc_eq M hM p hpL hpM, hanc_eq N hN p hpL hpN⟩
  · left
    rw [hto6_disj, hH_interY M hM, hH_interY N hN]
    exact not_disjoint_iff.2 ⟨p, mem_sdiff.2 ⟨hpM, hpL⟩, mem_sdiff.2 ⟨hpN, hpL⟩⟩

end EFL13Rank6
