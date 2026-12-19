module
public import EFL13.LowEndpoints
public import EFL13.AnchorShape
@[expose] public section
namespace EFL13Geometry
theorem last_four_at_twenty_six {m p t q f : ℕ} (hm : m = 26)
    (f1 : 0 < f) (f3 : f ≤ 3) (sk : ¬ (f=2 ∧ 3≤q ∨ f=3 ∧ 1≤q))
    (lines : p+t+q+f = m) (pairs : p+3*t+6*q+10*f = 78)
    (shape : lowRemainder m p t q f) (anchor : ¬ certifiedAnchorShape q f) :
    (p=5 ∧ t=19 ∧ q=1 ∧ f=1) ∨ (p=7 ∧ t=17 ∧ q=0 ∧ f=2) ∨
    (p=8 ∧ t=14 ∧ q=3 ∧ f=1) ∨ (p=11 ∧ t=9 ∧ q=5 ∧ f=1) := by
  obtain ⟨⟨capacity,empty1,empty2,quadlim,q8⟩,⟨quadParity,pairParity⟩,quadPair,triples⟩ := shape
  unfold certifiedAnchorShape at anchor
  have cap := capacity (by omega)
  have lim := quadlim f1
  interval_cases f <;> interval_cases q <;> simp_all <;> omega

end EFL13Geometry
