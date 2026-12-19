module
public import EFL13.M33Three.SevenBases

@[expose] public section

namespace EFL13M33Three.TwoAnchors
open EFL13Geometry EFL13Completion Finset

def twelve := otherProfiles.filter fun r => r.2.2.2.1 == 1 && r.2.2.2.2 == 1

theorem twelve_lengths : twelve.length = 12 ∧
    (twelve.map Prod.fst).toFinset = {32,34,36,38,40,42,44,46,48,50,52,54} := by decide +kernel

/-- Only the disjoint and the one-intersection core are needed for these rows. -/
theorem one_five_one_quad (away : CoreSol {five,quadAway}) (touch : CoreSol {five,quadTouch})
    (Q : Family) (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (q4 : count Q 4 = 1) (q5 : count Q 5 = 1) : Colorable Q := by
  obtain ⟨A,hA⟩ := card_eq_one.mp q5
  obtain ⟨B,hB⟩ := card_eq_one.mp q4
  have a : A ∈ Q.filter (fun L => L.card = 5) := by rw [hA]; simp
  have b : B ∈ Q.filter (fun L => L.card = 4) := by rw [hB]; simp
  obtain ⟨aq,ac⟩ := mem_filter.mp a
  obtain ⟨bq,bc⟩ := mem_filter.mp b
  have ne : A ≠ B := fun eq => by rw [eq] at ac; omega
  have inter := lin A aq B bq ne
  have colored : CoreSol {A,B} := by
    by_cases zero : (A ∩ B).card = 0
    · exact pair (D := five) (E := quadAway) (ac.trans (by decide)) (bc.trans (by decide))
        (zero.trans (by decide)) away
    · have one : (A ∩ B).card = 1 := by omega
      exact pair (D := five) (E := quadTouch) (ac.trans (by decide)) (bc.trans (by decide))
        (one.trans (by decide)) touch
  apply colored Q lin sz (insert_subset aq (singleton_subset_iff.mpr bq))
  intro L hl large
  have top := cap L hl
  by_cases eq : L.card = 5
  · have hh : L ∈ Q.filter (fun K => K.card = 5) := mem_filter.mpr ⟨hl,eq⟩
    rw [hA,mem_singleton] at hh
    simp [hh]
  · have hh : L ∈ Q.filter (fun K => K.card = 4) := mem_filter.mpr ⟨hl,by omega⟩
    rw [hB,mem_singleton] at hh
    simp [hh]

theorem for_twelve (away : CoreSol {five,quadAway}) (touch : CoreSol {five,quadTouch})
    (Q : Family) (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (row : (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ twelve) : Colorable Q := by
  have h := (List.mem_filter.mp row).2
  change ((count Q 4 == 1) && (count Q 5 == 1)) = true at h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact one_five_one_quad away touch Q sz lin cap h.1 h.2

end EFL13M33Three.TwoAnchors
