module
public import EFL13.LowEndpoints
@[expose] public section
namespace EFL13Geometry
theorem last_three_at_twenty_two {m p t q f : ℕ} (hm : m = 22)
    (f1 : 0 < f) (f3 : f ≤ 3) (sk : ¬ (f=2 ∧ 3≤q ∨ f=3 ∧ 1≤q))
    (lines : p+t+q+f = m) (pairs : p+3*t+6*q+10*f = 78)
    (shape : lowRemainder m p t q f) :
    (p=4 ∧ t=14 ∧ q=2 ∧ f=2) ∨ (p=5 ∧ t=11 ∧ q=5 ∧ f=1) ∨ (p=8 ∧ t=6 ∧ q=7 ∧ f=1) := by
  obtain ⟨⟨capacity,empty1,empty2,quadlim,q8⟩,⟨quadParity,pairParity⟩,quadPair,triples⟩ := shape
  have cap := capacity (by omega)
  have lim := quadlim f1
  interval_cases f <;> interval_cases q <;> simp_all <;> omega

end EFL13Geometry
