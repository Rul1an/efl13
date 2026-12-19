module
public import EFL13.LLGraph
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
@[expose] public section

/-!
# Demand points for a seven-point line

With `|L| = 7` the criterion (C1) reads `r a + o x ≤ 5 + |cols a ∩ cols x|`. A cross pair has
`r a ≤ 2` and `o x ≤ 5`. `D0` collects the outside points with a positive demand. Every point of
`D0` lies on at least three outside 2-lines (`deg_three`), and `|D0| ≤ 4` (`demand_le_four`,
double counting over the anchors with two projected lines).
-/

open Finset

namespace LL

variable {F : Finset Line} {L : Line}

def Out2 (F : Finset Line) (L : Line) : Finset Line := (Out F L).filter (·.card = 2)

def D0 (F : Finset Line) (L : Line) : Finset P :=
  (univ \ L).filter (fun x => ∃ a ∈ L, ({a, x} : Line) ∈ F ∧ 6 ≤ r F L a + o F L x)

/-- The cross partners of `a`: outside points not on an anchored line through `a`. -/
def avoid (F : Finset Line) (L : Line) (a : P) : Finset P :=
  (univ \ L).filter (fun y => ({a, y} : Line) ∈ F)

theorem r_le_two (g : Space F) (six : (univ \ L).card = 6) {a x : P} (ha : a ∈ L) (hx : x ∉ L)
    (hp : ({a, x} : Line) ∈ F) : r F L a ≤ 2 := by
  have h := left_budget g ha
  rw [degL_eq ha, six] at h
  have : 0 < ((univ \ L).filter (fun y => ({a, y} : Line) ∈ F)).card :=
    card_pos.2 ⟨x, mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hx⟩, hp⟩⟩
  omega

/-- Through `a ∈ L` and `z ∉ L` passes a cross pair or an anchored line. -/
theorem pair_or_anc (g : Space F) (hL : L ∈ F) {a z : P} (ha : a ∈ L) (hz : z ∉ L) :
    ({a, z} : Line) ∈ F ∨ ∃ M ∈ Anc F L, a ∈ M ∧ z ∈ M := by
  have az : a ≠ z := fun e => hz (e ▸ ha)
  obtain ⟨M, hM, aM, zM⟩ := g.complete a z az
  have ne : M ≠ L := fun e => hz (e ▸ zM)
  by_cases hp : M ∈ Hp F L
  · rcases hp_cases hp with h | h | h
    · exact absurd h ne
    · exact Or.inr ⟨M, h, aM, zM⟩
    · exact absurd (mem_filter.1 h).2 (not_disjoint_iff.2 ⟨a, aM, ha⟩)
  · obtain ⟨-, -, eqM, -⟩ := cross_of_not_hp g hL hM hp
    left
    have h1 : pick (M ∩ L) = a := by
      have := pick_mem (s := M ∩ L) ⟨a, mem_inter.2 ⟨aM, ha⟩⟩
      have m := meet_le g hL hM ne
      exact card_le_one.1 m _ this _ (mem_inter.2 ⟨aM, ha⟩)
    have h2 : pick (M \ L) = z := by
      have := pick_mem (s := M \ L) ⟨z, mem_sdiff.2 ⟨zM, hz⟩⟩
      have m : (M \ L).card ≤ 1 := by
        by_contra c; exact hp (mem_filter.2 ⟨hM, Or.inr (by omega)⟩)
      exact card_le_one.1 m _ this _ (mem_sdiff.2 ⟨zM, hz⟩)
    rw [eqM, h1, h2] at hM
    exact hM

/-- The outside lines through `x` use disjoint sets of the five other outside points. -/
theorem erase_sum (g : Space F) (six : (univ \ L).card = 6) {x : P} (hx : x ∉ L) :
    ∑ M ∈ thru (Out F L) x, (M.erase x).card ≤ 5 := by
  set T := thru (Out F L) x
  have inT : ∀ M ∈ T, M ∈ F ∧ x ∈ M ∧ Disjoint M L := fun M hM =>
    ⟨(mem_filter.1 (mem_thru.1 hM).1).1, (mem_thru.1 hM).2, (mem_filter.1 (mem_thru.1 hM).1).2⟩
  have pd : (T : Set Line).PairwiseDisjoint (fun M => M.erase x) := by
    intro M hM N hN ne
    rw [Function.onFun, disjoint_left]
    intro y yM yN
    exact ne (g.eq (inT M hM).1 (inT N hN).1 (ne_of_mem_erase yM).symm (inT M hM).2.1
      (mem_of_mem_erase yM) (inT N hN).2.1 (mem_of_mem_erase yN))
  have sub : T.biUnion (fun M => M.erase x) ⊆ (univ \ L).erase x := by
    intro y hy
    obtain ⟨M, hM, yM⟩ := mem_biUnion.1 hy
    exact mem_erase.2 ⟨ne_of_mem_erase yM, mem_sdiff.2 ⟨mem_univ _,
      disjoint_left.1 (inT M hM).2.2 (mem_of_mem_erase yM)⟩⟩
  have bound := card_le_card sub
  rw [card_biUnion pd, card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hx⟩), six] at bound
  exact bound

/-- A point with outside degree at least four lies on at least three outside 2-lines. -/
theorem deg_three (g : Space F) (six : (univ \ L).card = 6) {x : P} (hx : x ∉ L)
    (ho : 4 ≤ o F L x) :
    3 ≤ ((univ \ L).filter (fun u => ({x, u} : Line) ∈ Out2 F L)).card := by
  unfold o at ho
  have bound := erase_sum g six hx
  set T := thru (Out F L) x
  have inT : ∀ M ∈ T, M ∈ F ∧ x ∈ M ∧ Disjoint M L := fun M hM =>
    ⟨(mem_filter.1 (mem_thru.1 hM).1).1, (mem_thru.1 hM).2, (mem_filter.1 (mem_thru.1 hM).1).2⟩
  set T2 := T.filter (·.card = 2)
  have split : T2.card + (T.filter (fun M => ¬ M.card = 2)).card = T.card :=
    card_filter_add_card_filter_not (s := T) (fun M => M.card = 2)
  have low : T2.card + 2 * (T.filter (fun M => ¬ M.card = 2)).card ≤
      ∑ M ∈ T, (M.erase x).card := by
    rw [← sum_filter_add_sum_filter_not T (fun M => M.card = 2)]
    apply Nat.add_le_add
    · have := card_nsmul_le_sum T2 (fun M => (M.erase x).card) 1 (fun M hM => by
        have := (mem_filter.1 hM).2
        rw [card_erase_of_mem (inT M (mem_filter.1 hM).1).2.1]; omega)
      simpa using this
    · have := card_nsmul_le_sum (T.filter (fun M => ¬ M.card = 2)) (fun M => (M.erase x).card) 2
        (fun M hM => by
          have h1 := (mem_filter.1 hM).2
          have h2 := g.size M (inT M (mem_filter.1 hM).1).1
          rw [card_erase_of_mem (inT M (mem_filter.1 hM).1).2.1]; omega)
      simpa [mul_comm] using this
  have hT2 : 3 ≤ T2.card := by omega
  refine hT2.trans (countVia _ _ (fun M u => u ∈ M ∧ u ≠ x) ?_ ?_)
  · intro M hM
    obtain ⟨hMT, two⟩ := mem_filter.1 hM
    obtain ⟨fM, xM, dM⟩ := inT M hMT
    obtain ⟨u, uM, ux⟩ := exists_mem_ne (s := M) (by omega) x
    have eqM : M = {x, u} := (eq_of_subset_of_card_le (by
      intro z hz; rcases mem_insert.1 hz with hz | hz
      · rw [hz]; exact xM
      · rw [mem_singleton.1 hz]; exact uM) (by rw [two, card_pair ux.symm])).symm
    refine ⟨u, mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, disjoint_left.1 dM uM⟩, ?_⟩, uM, ux⟩
    rw [← eqM]
    exact mem_filter.2 ⟨(mem_thru.1 hMT).1, two⟩
  · rintro M hM N hN u - ⟨uM, ux⟩ ⟨uN, -⟩
    exact g.eq (inT M (mem_filter.1 hM).1).1 (inT N (mem_filter.1 hN).1).1 ux.symm
      (inT M (mem_filter.1 hM).1).2.1 uM (inT N (mem_filter.1 hN).1).2.1 uN

/-- Anchors with two anchored lines. -/
def PA (F : Finset Line) (L : Line) : Finset P := L.filter (fun a => r F L a = 2)

theorem o_le_five (g : Space F) (six : (univ \ L).card = 6) {x : P} (hx : x ∉ L) :
    o F L x ≤ 5 := by
  have := outside_budget g hx; omega

theorem anc_le_one (g : Space F) (six : (univ \ L).card = 6) {x : P} (hx : x ∉ L)
    (ho : 4 ≤ o F L x) : (thru (Anc F L) x).card ≤ 1 := by
  have := outside_budget g hx; omega

/-- A point of full outside degree lies on no anchored line. -/
theorem no_anc (g : Space F) (six : (univ \ L).card = 6) {x : P} (hx : x ∉ L)
    (ho : o F L x = 5) : ∀ M ∈ Anc F L, x ∉ M := by
  intro M hM xM
  have := outside_budget g hx
  have : 0 < (thru (Anc F L) x).card := card_pos.2 ⟨M, mem_thru.2 ⟨hM, xM⟩⟩
  omega

/-- The anchors of `PA` that do not have `z` as cross partner number at most `α z`. -/
theorem miss_le (g : Space F) (hL : L ∈ F) {z : P} (hz : z ∉ L) :
    ((PA F L).filter (fun a => z ∉ avoid F L a)).card ≤ (thru (Anc F L) z).card := by
  apply countVia _ _ (fun a M => a ∈ M)
  · intro a ha
    obtain ⟨haPA, hzav⟩ := mem_filter.1 ha
    rcases pair_or_anc g hL (mem_filter.1 haPA).1 hz with h | ⟨M, hM, aM, zM⟩
    · exact absurd (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hz⟩, h⟩) hzav
    · exact ⟨M, mem_thru.2 ⟨hM, zM⟩, aM⟩
  · intro a ha b hb M hM aM bM
    by_contra ab
    have hMA := (mem_thru.1 hM).1
    have := meet_le g hL (mem_filter.1 hMA).1 (mem_filter.1 hMA).2.1
    have aL := (mem_filter.1 (mem_filter.1 ha).1).1
    have bL := (mem_filter.1 (mem_filter.1 hb).1).1
    have sub : ({a, b} : Finset P) ⊆ M ∩ L := by
      intro y hy; rcases mem_insert.1 hy with hy | hy
      · rw [hy]; exact mem_inter.2 ⟨aM, aL⟩
      · rw [mem_singleton.1 hy]; exact mem_inter.2 ⟨bM, bL⟩
    have := card_le_card sub
    rw [card_pair ab] at this
    omega

theorem demand_le_four (g : Space F) (hL : L ∈ F) (six : (univ \ L).card = 6) :
    (D0 F L).card ≤ 4 := by
  classical
  have info : ∀ z ∈ D0 F L, z ∉ L ∧ 4 ≤ o F L z ∧
      ∃ a ∈ L, ({a, z} : Line) ∈ F ∧ 6 ≤ r F L a + o F L z := by
    intro z hz
    obtain ⟨hzX, a, aL, hp, hle⟩ := mem_filter.1 hz
    have hzL := (mem_sdiff.1 hzX).2
    have := r_le_two g six aL hzL hp
    exact ⟨hzL, by omega, a, aL, hp, hle⟩
  by_cases hPA : PA F L = ∅
  · rcases (D0 F L).eq_empty_or_nonempty with h | ⟨z0, hz0⟩
    · simp [h]
    obtain ⟨hz0L, -, a, aL, hp, hle⟩ := info z0 hz0
    have r1 : 1 ≤ r F L a := by have := o_le_five g six hz0L; omega
    obtain ⟨M, hM⟩ : (thru (Anc F L) a).Nonempty := card_pos.1 (by unfold r at r1; omega)
    have hMA := (mem_thru.1 hM).1
    have full5 : ∀ z ∈ D0 F L, o F L z = 5 := by
      intro z hz
      obtain ⟨hzL, -, a', a'L, hp', hle'⟩ := info z hz
      have h2 : r F L a' ≠ 2 := fun h => by
        have : a' ∈ PA F L := mem_filter.2 ⟨a'L, h⟩
        rw [hPA] at this; simp at this
      have := r_le_two g six a'L hzL hp'
      have := o_le_five g six hzL
      omega
    have sub : D0 F L ⊆ (univ \ L) \ (M \ L) := fun z hz =>
      mem_sdiff.2 ⟨(mem_filter.1 hz).1, fun hzM =>
        no_anc g six (info z hz).1 (full5 z hz) M hMA (mem_sdiff.1 hzM).1⟩
    have h1 := card_le_card sub
    rw [card_sdiff_of_subset (fun y hy => mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hy).2⟩),
      six] at h1
    have := (mem_filter.1 hMA).2.2.2
    omega
  set t := (PA F L).card with ht
  have tpos : 1 ≤ t := card_pos.2 (nonempty_iff_ne_empty.2 hPA)
  have each : ∀ z ∈ D0 F L, 1 ≤ ((PA F L).filter (fun a => z ∈ avoid F L a)).card ∧
      t ≤ ((PA F L).filter (fun a => z ∈ avoid F L a)).card + 1 := by
    intro z hz
    obtain ⟨hzL, ho4, a, aL, hp, hle⟩ := info z hz
    have split : ((PA F L).filter (fun a => z ∈ avoid F L a)).card +
        ((PA F L).filter (fun a => z ∉ avoid F L a)).card = t :=
      card_filter_add_card_filter_not (s := PA F L) (fun a => z ∈ avoid F L a)
    have miss := miss_le g hL hzL
    have a1 := anc_le_one g six hzL ho4
    refine ⟨?_, by omega⟩
    by_cases r2 : r F L a = 2
    · exact card_pos.2 ⟨a, mem_filter.2 ⟨mem_filter.2 ⟨aL, r2⟩,
        mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hzL⟩, hp⟩⟩⟩
    · have := r_le_two g six aL hzL hp
      have := o_le_five g six hzL
      have := outside_budget g hzL
      omega
  have dc : ∑ a ∈ PA F L, ((D0 F L).filter (fun z => z ∈ avoid F L a)).card =
      ∑ z ∈ D0 F L, ((PA F L).filter (fun a => z ∈ avoid F L a)).card := by
    simp only [card_filter]; exact sum_comm
  have up : ∑ a ∈ PA F L, ((D0 F L).filter (fun z => z ∈ avoid F L a)).card ≤ t * 2 := by
    have := sum_le_card_nsmul (PA F L) (fun a => ((D0 F L).filter (fun z => z ∈ avoid F L a)).card)
      2 (fun a ha => by
        refine (card_le_card (fun z hz => (mem_filter.1 hz).2)).trans ?_
        have h := left_budget g (mem_filter.1 ha).1
        rw [degL_eq (mem_filter.1 ha).1, six, (mem_filter.1 ha).2] at h
        unfold avoid; omega)
    simpa using this
  have low1 : (D0 F L).card * 1 ≤
      ∑ z ∈ D0 F L, ((PA F L).filter (fun a => z ∈ avoid F L a)).card := by
    have := card_nsmul_le_sum (D0 F L)
      (fun z => ((PA F L).filter (fun a => z ∈ avoid F L a)).card) 1 (fun z hz => (each z hz).1)
    simpa using this
  have low2 : (D0 F L).card * (t - 1) ≤
      ∑ z ∈ D0 F L, ((PA F L).filter (fun a => z ∈ avoid F L a)).card := by
    have := card_nsmul_le_sum (D0 F L)
      (fun z => ((PA F L).filter (fun a => z ∈ avoid F L a)).card) (t - 1)
      (fun z hz => by have := (each z hz).2; omega)
    simpa using this
  by_contra h
  push Not at h
  have h5 : 5 * (t - 1) ≤ (D0 F L).card * (t - 1) := Nat.mul_le_mul_right _ h
  have := h5.trans low2
  omega

end LL

