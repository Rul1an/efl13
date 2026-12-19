module
public import EFL13.Rank5Local.K8Integral
public import EFL13.Rank5Local.K8TwoStars
public import EFL13.Rank5Local.K8StarHall
@[expose] public section

namespace EFLTwoStars
open Finset
variable {C : Type*} [Fintype C] [DecidableEq C]

/-- At each of eight points choose two distinct available classes. Each star
uses each class at most once. -/
theorem stars_of_degrees (N : C → Finset (Fin 8)) (cc : Fin 8 → ℕ)
    (cap : ∀ c, (N c).card ≤ 4)
    (deg : ∀ x, 3 + cc x ≤ (univ.filter fun c => x ∈ N c).card)
    (top : ∀ x, cc x ≤ 3) (sum16 : 16 ≤ ∑ x, cc x) :
    ∃ σ τ : Fin 8 → C, Function.Injective σ ∧ Function.Injective τ ∧
      ∀ x, x ∈ N (σ x) ∧ x ∈ N (τ x) ∧ σ x ≠ τ x := by
  let adj (x : Fin 8) := univ.filter (fun c => x ∈ N c)
  have cut (S : Finset (Fin 8)) : 2*S.card ≤ ∑ c, min 2 (aCount adj S c) := by
    simpa only [adj,aCount_eq] using hall_phi N cc cap deg top sum16 S
  obtain ⟨g,good,distinct,load⟩ := two_factor adj cut
  obtain ⟨σ,τ,one,two,allowed⟩ := stars_of_two_factor adj g good distinct load
  exact ⟨σ,τ,one,two,fun x => ⟨(mem_filter.mp (allowed x).1).2,
    (mem_filter.mp (allowed x).2.1).2,(allowed x).2.2⟩⟩

end EFLTwoStars
