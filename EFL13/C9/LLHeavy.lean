module
public import EFL13.C9.LLRule6
@[expose] public section

/-!
# The degeneracy condition from heavy lines

`deg_of_heavy`: a set `T` of lines with weights `A` has the degeneracy property of `greedy_deg`
(every nonempty `S ⊆ T` has a line `M` with `A M + |S-neighbours of M| < 12`) when
* every line of `T` outside `P` already has `A M + |T-neighbours| < 12`, and
* every heavy line of `P` (with `A M + |P-neighbours| ≥ 12`) has `A M + |heavy neighbours| < 12`.

`out2_conf`: with seven outside points an outside 2-line meets at most ten other lines of `H'`.
So outside 2-lines satisfy the first condition with `A M ≤ |fixed neighbours| + 1`.
-/

open Finset

namespace LL

variable {F : Finset Line} {L : Line}

/-- Lines of `P` whose weight with all `P`-neighbours reaches 12. -/
def heavyOf (P : Finset Line) (A : Line → ℕ) : Finset Line :=
  P.filter (fun M => 12 ≤ A M + (P.filter (Conf M)).card)

theorem deg_of_heavy (T P : Finset Line) (A : Line → ℕ)
    (outer : ∀ M ∈ T, M ∉ P → A M + (T.filter (Conf M)).card < 12)
    (heavy : ∀ M ∈ heavyOf P A, A M + ((heavyOf P A).filter (Conf M)).card < 12) :
    ∀ S ⊆ T, S.Nonempty → ∃ M ∈ S, A M + (S.filter (Conf M)).card < 12 := by
  intro S hS ⟨M0, hM0⟩
  have mono : ∀ M {U V : Finset Line}, U ⊆ V → A M + (V.filter (Conf M)).card < 12 →
      A M + (U.filter (Conf M)).card < 12 := fun M U V hUV h =>
    lt_of_le_of_lt (Nat.add_le_add_left (card_le_card (filter_subset_filter _ hUV)) _) h
  by_cases h1 : ∃ M ∈ S, M ∉ P
  · obtain ⟨M, hM, hMP⟩ := h1
    exact ⟨M, hM, mono M hS (outer M (hS hM) hMP)⟩
  push Not at h1
  by_cases h2 : ∃ M ∈ S, M ∉ heavyOf P A
  · obtain ⟨M, hM, hMH⟩ := h2
    have : A M + (P.filter (Conf M)).card < 12 := by
      by_contra c
      exact hMH (mem_filter.2 ⟨h1 M hM, by omega⟩)
    exact ⟨M, hM, mono M (fun N hN => h1 N hN) this⟩
  push Not at h2
  exact ⟨M0, hM0, mono M0 (fun N hN => h2 N hN) (heavy M0 (h2 M0 hM0))⟩

theorem thru_hp_le {x : P} (hx : x ∉ L) :
    (thru (Hp F L) x).card ≤ (thru (Anc F L) x).card + o F L x := by
  classical
  refine (card_le_card (s := thru (Hp F L) x) (t := thru (Anc F L) x ∪ thru (Out F L) x)
    fun N hN => ?_).trans (card_union_le _ _)
  obtain ⟨hNH, xN⟩ := mem_thru.1 hN
  rcases hp_cases hNH with rfl | h | h
  · exact absurd xN hx
  · exact mem_union_left _ (mem_thru.2 ⟨h, xN⟩)
  · exact mem_union_right _ (mem_thru.2 ⟨h, xN⟩)

theorem out2_conf (g : Space F) (seven : (univ \ L).card = 7) {M : Line} (hM : M ∈ Out F L)
    (two : M.card = 2) : ((Hp F L).filter (Conf M)).card ≤ 10 := by
  classical
  obtain ⟨x, y, xy, rfl⟩ := card_eq_two.1 two
  have dis := (mem_filter.1 hM).2
  have hx : x ∉ L := disjoint_left.1 dis (mem_insert_self _ _)
  have hy : y ∉ L := disjoint_left.1 dis (mem_insert_of_mem (mem_singleton_self _))
  have Mx : ({x, y} : Line) ∈ thru (Hp F L) x :=
    mem_thru.2 ⟨mem_filter.2 ⟨(mem_filter.1 hM).1, Or.inr (by
      rw [sdiff_eq_self_of_disjoint dis, two])⟩, mem_insert_self _ _⟩
  have My : ({x, y} : Line) ∈ thru (Hp F L) y :=
    mem_thru.2 ⟨(mem_thru.1 Mx).1, mem_insert_of_mem (mem_singleton_self _)⟩
  have sub : (Hp F L).filter (Conf {x, y}) ⊆
      ((thru (Hp F L) x).erase {x, y}) ∪ ((thru (Hp F L) y).erase {x, y}) := by
    intro N hN
    obtain ⟨hNH, ne, meet⟩ := mem_filter.1 hN
    obtain ⟨z, zM, zN⟩ := not_disjoint_iff.1 meet
    rcases mem_insert.1 zM with rfl | hz
    · exact mem_union_left _ (mem_erase.2 ⟨ne.symm, mem_thru.2 ⟨hNH, zN⟩⟩)
    · rw [mem_singleton.1 hz] at zN
      exact mem_union_right _ (mem_erase.2 ⟨ne.symm, mem_thru.2 ⟨hNH, zN⟩⟩)
  have bx := outside_budget g hx
  have by' := outside_budget g hy
  have tx := thru_hp_le (F := F) hx
  have ty := thru_hp_le (F := F) hy
  have ex := card_erase_of_mem Mx
  have ey := card_erase_of_mem My
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

end LL

