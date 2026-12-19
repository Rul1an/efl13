module
public import EFL13.M33Three.ReserveFlat
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}

theorem flat_top (lin : Linear Q) (t : count Q 3 = 13) (flat : Flat Q)
    (p : Fin 13) : degree Q p ≤ 4 := by
  by_contra! highp
  have pos : 0 < degree Q p := by omega
  have hi := degree_le_six lin p
  let B := support Q p
  have sz : B.card = 2 * degree Q p + 1 := support_size lin p pos
  have pin : p ∈ B := by
    obtain ⟨L,hl⟩ := card_pos.mp pos
    exact mem_biUnion.mpr ⟨L,hl,(mem_filter.mp hl).2⟩
  have sc : Bᶜ.card = 13 - B.card := by rw [card_compl,Fintype.card_fin]
  have se := card_erase_of_mem pin
  have s := sum_add_sum_compl B (degree Q)
  rw [sum39 Q t,← add_sum_erase _ _ pin] at s
  have e := sum_add_sum_compl B (fun q => degree Q q * degree Q q)
  have bd := flat_energy t flat
  unfold energy at bd
  rw [← add_sum_erase _ _ pin] at e
  have a := (tangent lin (B.erase p)).1
  have c := (tangent lin Bᶜ).2
  have far := outside_star lin t flat p pos
  change 39 + degree Q p * degree Q p ≤ (∑ q ∈ Bᶜ, degree Q q) + 11 * degree Q p at far
  rcases (show degree Q p = 5 ∨ degree Q p = 6 by omega) with hp|hp <;>
    rw [hp] at sz s e far <;> omega

theorem distribution (top : ∀ p, degree Q p ≤ 4) (t : count Q 3 = 13) :
    (low Q 0).card + (low Q 1).card + (low Q 2).card + (low Q 3).card + (low Q 4).card = 13 ∧
    (low Q 1).card + (low Q 2).card * 2 + (low Q 3).card * 3 + (low Q 4).card * 4 = 39 ∧
    (low Q 1).card + (low Q 2).card * 4 + (low Q 3).card * 9 + (low Q 4).card * 16 = energy Q := by
  have tally (f : ℕ → ℕ) :
      (low Q 0).card * f 0 + (low Q 1).card * f 1 + (low Q 2).card * f 2 +
        (low Q 3).card * f 3 + (low Q 4).card * f 4 = ∑ p, f (degree Q p) := by
    have one (p : Fin 13) (_ : p ∈ univ) :
        (if degree Q p = 0 then f 0 else 0) + (if degree Q p = 1 then f 1 else 0) +
        (if degree Q p = 2 then f 2 else 0) + (if degree Q p = 3 then f 3 else 0) +
        (if degree Q p = 4 then f 4 else 0) = f (degree Q p) := by
      have := top p
      rcases (show degree Q p = 0 ∨ degree Q p = 1 ∨ degree Q p = 2 ∨ degree Q p = 3 ∨ degree Q p = 4 by omega)
        with h|h|h|h|h <;> simp [h]
    have eq := sum_congr rfl one
    simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at eq
    exact eq
  refine ⟨?_,?_,?_⟩
  · simpa using tally (fun _ => 1)
  · simpa [sum39 Q t] using tally (fun i => i)
  · simpa [energy] using tally (fun i => i*i)
end EFL13M33Three.Outside.Regular.Reserve
