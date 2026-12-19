module
public import EFL13.SixPairSupport
@[expose] public section

namespace EFLOddLines
open EFL13Geometry EFLThreeFivesM25 Finset

/-- A twenty-second triple can have its own colour. -/
theorem triples_twelve (T : Family) (lin : Linear T) (tri : ∀ L ∈ T, L.card = 3)
    (small : T.card ≤ 22) : EFLCritical.Colorable T 12 := by
  by_cases pop : T.Nonempty
  · obtain ⟨L,hL⟩ := pop
    have le : (T.erase L).card ≤ 21 := by rw [card_erase_of_mem hL]; omega
    have a := EFLM26OneQuad.triples_colorable_eleven (T.erase L)
      (fun X h Y m ne => lin X (mem_of_mem_erase h) Y (mem_of_mem_erase m) ne)
      (fun X h => tri X (mem_of_mem_erase h)) le
    have b : EFL13Pencils.Col {L} 1 := EFL13Pencils.own (by simp)
    exact EFLCritical.restrict (fun X h => by
      by_cases eq : X = L
      · exact mem_union_right _ (mem_singleton.mpr eq)
      · exact mem_union_left _ (mem_erase.mpr ⟨eq,h⟩)) (EFL13Pencils.join a b)
  · exact EFL13Pencils.own (by rw [not_nonempty_iff_eq_empty.mp pop]; simp)

theorem one_quad_six_pairs (Q : Family) (g : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (q : count Q 4 ≤ 1) (p : count Q 2 ≤ 6)
    (t : count Q 3 ≤ 22) : EFL13Completion.Colorable Q := by
  let A := Q.filter (·.card = 4)
  have incl : evenSupport Q ⊆ A.biUnion id := by
    intro x h
    obtain ⟨L,m,xl⟩ := mem_biUnion.mp h
    obtain ⟨hl,ne,even⟩ := mem_filter.mp m
    have ub := cap L hl
    have lb := g.size L hl
    exact mem_biUnion.mpr ⟨L,mem_filter.mpr ⟨hl,by omega⟩,xl⟩
  have size : (A.biUnion id).card ≤ 4 := by
    by_cases empty : A = ∅
    · simp [empty]
    · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      change A.card ≤ 1 at q
      obtain ⟨L,h⟩ := card_eq_one.mp (show A.card = 1 by omega)
      have mem : L ∈ A := h ▸ mem_singleton_self L
      have four := (mem_filter.mp mem).2
      simpa [h] using four.le
  apply lift_small_even_support Q g p ((card_le_card incl).trans (by omega))
  let T := Q.filter (·.card = 3)
  have a := triples_twelve T
    (fun L h M m ne => g.linear L (mem_filter.mp h).1 M (mem_filter.mp m).1 ne)
    (fun L h => (mem_filter.mp h).2) t
  have b : EFL13Pencils.Col A 1 := EFL13Pencils.own q
  apply EFLCritical.restrict _ (EFL13Pencils.join a b)
  intro L h
  obtain ⟨hl,low⟩ := mem_filter.mp h
  have high := cap L hl
  by_cases three : L.card = 3
  · exact mem_union_left _ (mem_filter.mpr ⟨hl,three⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hl,by omega⟩)

end EFLOddLines
