module
public import EFL13.LowEndpoints
@[expose] public section
namespace EFL13Geometry
theorem last_three_at_twenty_one {m p t q f : ℕ} (hm : m = 21)
    (f1 : 0 < f) (f3 : f ≤ 3) (sk : ¬ (f=2 ∧ 3≤q ∨ f=3 ∧ 1≤q))
    (lines : p+t+q+f = m) (pairs : p+3*t+6*q+10*f = 78)
    (shape : lowRemainder m p t q f) :
    (p=2 ∧ t=14 ∧ q=4 ∧ f=1) ∨ (p=3 ∧ t=15 ∧ q=0 ∧ f=3) ∨ (p=5 ∧ t=9 ∧ q=6 ∧ f=1) := by
  obtain ⟨⟨capacity,empty1,empty2,quadlim,q8⟩,⟨quadParity,pairParity⟩,quadPair,triples⟩ := shape
  have cap := capacity (by omega)
  have lim := quadlim f1
  interval_cases f <;> interval_cases q <;> simp_all <;> omega

end EFL13Geometry
