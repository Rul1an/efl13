module
public import EFL13.F3Colour
public import EFL13.F3Check
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

/-! Twelve-degeneracy of every linear family whose lines with at least four points are
exactly the standard fives and quads, with at most thirteen lines of size at least three. -/
namespace EFLF3
open Finset

abbrev Fam := Finset (Finset (Fin 13))

theorem mem_longLine {j : ℕ} {x : Fin 13} : x ∈ longLine j ↔ (longMask j).testBit x.val = true := by
  simp [longLine]

theorem mem_std {q : ℕ} {S : Finset (Fin 13)} : S ∈ std q ↔ ∃ j < 3 + q, longLine j = S := by
  simp [std]

theorem two_le_inter {M N : Finset (Fin 13)} {a b : Fin 13} (ne : a ≠ b)
    (am : a ∈ M) (bm : b ∈ M) (an : a ∈ N) (bn : b ∈ N) : 2 ≤ (M ∩ N).card := by
  have sub : ({a, b} : Finset (Fin 13)) ⊆ M ∩ N := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_inter.mpr ⟨am, an⟩
    · rw [mem_singleton.mp hv]
      exact mem_inter.mpr ⟨bm, bn⟩
  simpa [card_pair ne] using card_le_card sub

/-- Pairwise disjoint pieces inside `U` have total size at most `|U|`. -/
theorem pieces {ι : Type*} [DecidableEq ι] (T : Finset ι) (t : ι → Finset (Fin 13))
    (U : Finset (Fin 13)) (sub : ∀ M ∈ T, t M ⊆ U)
    (disj : ∀ M ∈ T, ∀ M' ∈ T, M ≠ M' → Disjoint (t M) (t M')) :
    ∑ M ∈ T, (t M).card ≤ U.card := by
  rw [← card_biUnion disj]
  exact card_le_card (biUnion_subset.mpr sub)

/-- Short lines through `x` meet only in `x`: pairs use one point of `A ⊆ U`,
triples two points of `U`, so twice their number is at most `|U| + |A|`. -/
theorem pencil (T : Fam) (x : Fin 13) (U A : Finset (Fin 13)) (hx : ∀ M ∈ T, x ∈ M)
    (linear : ∀ M ∈ T, ∀ M' ∈ T, M ≠ M' → (M ∩ M').card ≤ 1)
    (sz : ∀ M ∈ T, 2 ≤ M.card ∧ M.card ≤ 3)
    (hU : ∀ M ∈ T, M.erase x ⊆ U) (hA : ∀ M ∈ T, M.card = 2 → M.erase x ⊆ A) :
    2 * T.card ≤ U.card + A.card := by
  have disj : ∀ M ∈ T, ∀ M' ∈ T, M ≠ M' → Disjoint (M.erase x) (M'.erase x) := by
    intro M hm M' hm' ne
    refine disjoint_left.mpr (fun y hy hy' => ?_)
    have two := two_le_inter (ne_of_mem_erase hy).symm (hx M hm) (mem_of_mem_erase hy)
      (hx M' hm') (mem_of_mem_erase hy')
    have := linear M hm M' hm' ne
    omega
  have total := pieces T (fun M => M.erase x) U hU disj
  have pairs := pieces (T.filter (fun M => M.card = 2)) (fun M => M.erase x) A
    (fun M hm => hA M (mem_filter.mp hm).1 (mem_filter.mp hm).2)
    (fun M hm M' hm' ne => disj M (mem_filter.mp hm).1 M' (mem_filter.mp hm').1 ne)
  have ones : ∑ M ∈ T.filter (fun M => M.card = 2), (M.erase x).card =
      (T.filter (fun M => M.card = 2)).card := by
    rw [card_eq_sum_ones]
    apply sum_congr rfl
    intro M hm
    rw [card_erase_of_mem (hx M (mem_filter.mp hm).1), (mem_filter.mp hm).2]
  have each : ∀ M ∈ T, 2 ≤ (M.erase x).card + if M.card = 2 then 1 else 0 := by
    intro M hm
    rw [card_erase_of_mem (hx M hm)]
    have := sz M hm
    split_ifs <;> omega
  have s := sum_le_sum each
  rw [sum_add_distrib, ← sum_filter] at s
  have one : (∑ _M ∈ T.filter (fun M => M.card = 2), 1) = (T.filter (fun M => M.card = 2)).card := by
    simp
  have two : (∑ _M ∈ T, 2) = 2 * T.card := by simp [mul_comm]
  rw [one, two] at s
  omega

theorem rank_pair {q : ℕ} {x u : Fin 13} (ne : x ≠ u) : rank q {x, u} = psi q x u := by
  simp [rank, psi, card_pair ne, sum_pair ne]

theorem rank_small {q : ℕ} {L : Finset (Fin 13)} (h : L.card < 3) : rank q L ≤ 7 := by
  simp only [rank, show ¬3 ≤ L.card by omega, ite_false]
  exact phaseOf_le _

theorem rank_big {q : ℕ} {L : Finset (Fin 13)} (h : 3 ≤ L.card) : rank q L = 8 := by
  simp [rank, h]

section Family
variable {q : ℕ} {Q : Fam}
  (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
  (mem : ∀ S ∈ std q, S ∈ Q)
include linear mem

/-- Two points of a short line of the family lie on no common standard long line. -/
theorem apart_of_mem (hq : q ≤ 3) {M : Finset (Fin 13)} (hm : M ∈ Q) (small : M.card ≤ 3)
    {a b : Fin 13} (ha : a ∈ M) (hb : b ∈ M) (ne : a ≠ b) : apart q a b := by
  intro j hj ⟨ja, jb⟩
  have sj : longLine j ∈ Q := mem _ (mem_std.mpr ⟨j, hj, rfl⟩)
  have big := (longLine_card j (by omega)).1
  have neq : M ≠ longLine j := fun e => by rw [e] at small; omega
  have two := two_le_inter ne ha hb (mem_longLine.mpr ja) (mem_longLine.mpr jb)
  have := linear M hm _ sj neq
  omega

/-- The lines through `x` that are present when `{x,u}` is removed. -/
theorem star_bound (hq : q ≤ 3) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (long : ∀ L ∈ Q, 4 ≤ L.card → L ∈ std q) {x u : Fin 13} (ne : x ≠ u) (hl : {x, u} ∈ Q) :
    (Q.filter (fun M => M ≠ {x, u} ∧ x ∈ M ∧ rank q {x, u} ≤ rank q M)).card ≤ budget q x u := by
  set S := Q.filter (fun M => M ≠ {x, u} ∧ x ∈ M ∧ rank q {x, u} ≤ rank q M)
  have split := card_filter_add_card_filter_not (s := S) (fun M => 4 ≤ M.card)
  have longB : (S.filter (fun M => 4 ≤ M.card)).card ≤ lc q x := by
    have sub : S.filter (fun M => 4 ≤ M.card) ⊆
        ((range (3 + q)).filter (fun j => (longMask j).testBit x.val)).image longLine := by
      intro M hm
      obtain ⟨hs, big⟩ := mem_filter.mp hm
      obtain ⟨mq, _, xm, _⟩ := mem_filter.mp hs
      obtain ⟨j, hj, rfl⟩ := mem_std.mp (long _ mq big)
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, mem_longLine.mp xm⟩, rfl⟩
    exact (card_le_card sub).trans card_image_le
  have facts : ∀ M ∈ S.filter (fun M => ¬4 ≤ M.card), M ∈ Q ∧ x ∈ M ∧ u ∉ M ∧ M.card ≤ 3 ∧
      rank q {x, u} ≤ rank q M := by
    intro M hm
    obtain ⟨hs, small⟩ := mem_filter.mp hm
    obtain ⟨mq, mne, xm, r⟩ := mem_filter.mp hs
    refine ⟨mq, xm, fun um => ?_, by omega, r⟩
    have two := two_le_inter ne xm um (mem_insert_self x {u}) (mem_insert_of_mem (mem_singleton_self u))
    have := linear M mq _ hl mne
    omega
  have pairCase : ∀ M ∈ S.filter (fun M => ¬4 ≤ M.card), M.card = 2 → ∀ y ∈ M.erase x,
      psi q x u ≤ psi q x y := by
    intro M hm two y hy
    obtain ⟨_, xm, _, _, r⟩ := facts M hm
    have yx := ne_of_mem_erase hy
    have eq : ({x, y} : Finset (Fin 13)) = M := by
      apply eq_of_subset_of_card_le
      · intro v hv
        rcases mem_insert.mp hv with rfl | hv
        · exact xm
        · exact (mem_singleton.mp hv) ▸ mem_of_mem_erase hy
      · rw [card_pair yx.symm, two]
    rw [← eq, rank_pair ne, rank_pair yx.symm] at r
    exact r
  have shortB : 2 * (S.filter (fun M => ¬4 ≤ M.card)).card ≤
      (shortPts q x u).card + (pairPts q x u).card := by
    apply pencil _ x
    · exact fun M hm => (facts M hm).2.1
    · exact fun M hm M' hm' => linear M (facts M hm).1 M' (facts M' hm').1
    · exact fun M hm => ⟨size M (facts M hm).1, (facts M hm).2.2.2.1⟩
    · intro M hm y hy
      obtain ⟨mq, xm, um, small, _⟩ := facts M hm
      have yx := ne_of_mem_erase hy
      have ym := mem_of_mem_erase hy
      have yu : y ≠ u := fun e => um (e ▸ ym)
      refine mem_filter.mpr ⟨mem_univ _, yx, yu, apart_of_mem linear mem hq mq small xm ym yx.symm, ?_⟩
      by_cases two : M.card = 2
      · exact Or.inl (pairCase M hm two y hy)
      · right
        have three : M.card = 3 := by have := size M mq; omega
        have c : ((M.erase x).erase y).card = 1 := by
          rw [card_erase_of_mem hy, card_erase_of_mem xm, three]
        obtain ⟨w, hw⟩ := card_eq_one.mp c
        have wm : w ∈ (M.erase x).erase y := hw ▸ mem_singleton_self w
        have wy := ne_of_mem_erase wm
        have wx := ne_of_mem_erase (mem_of_mem_erase wm)
        have wM := mem_of_mem_erase (mem_of_mem_erase wm)
        exact ⟨w, wx, fun e => um (e ▸ wM), wy, apart_of_mem linear mem hq mq small xm wM wx.symm,
          apart_of_mem linear mem hq mq small ym wM wy.symm⟩
    · intro M hm two y hy
      obtain ⟨mq, xm, um, small, _⟩ := facts M hm
      have yx := ne_of_mem_erase hy
      have ym := mem_of_mem_erase hy
      exact mem_filter.mpr ⟨mem_univ _, yx, fun e => um (e ▸ ym),
        apart_of_mem linear mem hq mq small xm ym yx.symm, pairCase M hm two y hy⟩
  unfold budget
  omega

/-- Every such family is 12-degenerate, by removing lines in increasing `rank`. -/
theorem standard_degenerate (hq : q = 1 ∨ q = 2 ∨ q = 3) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (long : ∀ L ∈ Q, 4 ≤ L.card → L ∈ std q)
    (top : (Q.filter (fun L => 3 ≤ L.card)).card ≤ 13) : Degenerate 12 Q := by
  have hq3 : q ≤ 3 := by omega
  apply degenerate_of_rank (rank q)
  intro L hl
  by_cases big : 3 ≤ L.card
  · have sub : Q.filter (fun M => M ≠ L ∧ (L ∩ M).Nonempty ∧ rank q L ≤ rank q M) ⊆
        (Q.filter (fun L => 3 ≤ L.card)).erase L := by
      intro M hm
      obtain ⟨mq, ne, _, r⟩ := mem_filter.mp hm
      rw [rank_big big] at r
      have : 3 ≤ M.card := by
        by_contra h
        have := rank_small (q := q) (show M.card < 3 by omega)
        omega
      exact mem_erase.mpr ⟨ne, mem_filter.mpr ⟨mq, this⟩⟩
    have e := card_erase_of_mem (show L ∈ Q.filter (fun L => 3 ≤ L.card) from mem_filter.mpr ⟨hl, big⟩)
    have := card_le_card sub
    omega
  · have two : L.card = 2 := by have := size L hl; omega
    obtain ⟨x, u, ne, rfl⟩ := card_eq_two.mp two
    have flip : ({u, x} : Finset (Fin 13)) = {x, u} := pair_comm u x
    have sx := star_bound linear mem hq3 size long ne hl
    have su := star_bound linear mem hq3 size long ne.symm (flip ▸ hl)
    rw [flip] at su
    have sub : Q.filter (fun M => M ≠ {x, u} ∧ ({x, u} ∩ M).Nonempty ∧ rank q {x, u} ≤ rank q M) ⊆
        Q.filter (fun M => M ≠ {x, u} ∧ x ∈ M ∧ rank q {x, u} ≤ rank q M) ∪
        Q.filter (fun M => M ≠ {x, u} ∧ u ∈ M ∧ rank q {x, u} ≤ rank q M) := by
      intro M hm
      obtain ⟨mq, mne, ⟨v, hv⟩, r⟩ := mem_filter.mp hm
      obtain ⟨vl, vm⟩ := mem_inter.mp hv
      rcases mem_insert.mp vl with rfl | vu
      · exact mem_union_left _ (mem_filter.mpr ⟨mq, mne, vm, r⟩)
      · rw [mem_singleton.mp vu] at vm
        exact mem_union_right _ (mem_filter.mpr ⟨mq, mne, vm, r⟩)
    have ap := apart_of_mem linear mem hq3 hl (by rw [two]; omega) (mem_insert_self x {u})
      (mem_insert_of_mem (mem_singleton_self u)) ne
    have k := check q hq x u ne ap
    have := (card_le_card sub).trans (card_union_le _ _)
    omega

end Family

end EFLF3

