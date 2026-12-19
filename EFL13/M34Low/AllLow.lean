module
public import EFL13.M34Low.FourHub
public import EFL13.M34Low.FiveHub
public import EFL13.M32Low.Result
@[expose] public section

namespace EFLM34Low
open Finset EFL13Geometry EFLThreeFivesM25 EFLM32Low

theorem m34_p12_t22_q0_f0_low_pair_degree_colorable (Q : Family)
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cover : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (p12 : count Q 2 = 12) (t22 : count Q 3 = 22)
    (q0 : count Q 4 = 0) (f0 : count Q 5 = 0)
    (max4 : ∀ x : Fin 13, deg (Q.filter (·.card = 2)) x ≤ 4) :
    EFL13Completion.Colorable Q := by
  let P := Q.filter (·.card = 2)
  let B := hubs P
  have gp (L : Line) (l : L ∈ P) : L.card = 2 := (mem_filter.mp l).2
  have every (L : Line) (hl : L ∈ P) : (∑ _x ∈ L, 1) = 2 := by simpa using gp L hl
  have e := EFLShortQuadNine.double_count P (fun _ => 1)
  rw [sum_congr rfl every,sum_const,nsmul_eq_mul,Nat.cast_id] at e
  have total : (∑ x : Fin 13, deg P x) = 24 := by
    change P.card = 12 at p12
    simpa [deg,incident,EFLShortQuadNine.star,p12] using e
  have some := sum_le_sum_of_subset (subset_univ B) (f := deg P)
  rw [sum_congr rfl (fun x hx => mem_hubs.mp hx),sum_const,nsmul_eq_mul,Nat.cast_id,total] at some
  change B.card * 4 ≤ 24 at some
  have capB : B.card ≤ 6 := by omega
  by_cases small : B.card ≤ 3
  · apply color_with_at_most_three_hubs Q ⟨size,lin,cover⟩ ?_ max4 small
    intro L l
    have top := cap L l
    have absent (k : ℕ) (empty : count Q k = 0) : L.card ≠ k := by
      intro eq
      have pos : 0 < count Q k := card_pos.mpr ⟨L,mem_filter.mpr ⟨l,eq⟩⟩
      omega
    have h4 := absent 4 q0
    have h5 := absent 5 f0
    omega
  obtain h4 | h5 | h6 : B.card = 4 ∨ B.card = 5 ∨ B.card = 6 := by omega
  · exact m34_p12_t22_q0_f0_four_hubs_colorable Q size lin cover cap p12 t22 q0 f0 max4 h4
  · exact m34_p12_t22_q0_f0_five_hubs_colorable Q size lin cover cap p12 t22 q0 f0 max4 h5
  · exact m34_p12_t22_q0_f0_six_hubs_colorable Q size lin cover cap p12 t22 q0 f0 h6

end EFLM34Low
