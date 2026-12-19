module
public import EFL13.LowEndpoints
public import EFL13.AnchorShape
@[expose] public section
namespace EFL13Geometry
theorem last_four_at_twenty_five {m p t q f : ℕ} (hm : m = 25)
    (f1 : 0 < f) (f3 : f ≤ 3) (sk : ¬ (f=2 ∧ 3≤q ∨ f=3 ∧ 1≤q))
    (lines : p+t+q+f = m) (pairs : p+3*t+6*q+10*f = 78)
    (shape : lowRemainder m p t q f) (anchor : ¬ certifiedAnchorShape q f) :
    (p=5 ∧ t=17 ∧ q=2 ∧ f=1) ∨ (p=7 ∧ t=15 ∧ q=1 ∧ f=2) ∨
    (p=8 ∧ t=12 ∧ q=4 ∧ f=1) ∨ (p=9 ∧ t=13 ∧ q=0 ∧ f=3) := by
  obtain ⟨⟨capacity,empty1,empty2,quadlim,q8⟩,⟨quadParity,pairParity⟩,quadPair,triples⟩ := shape
  unfold certifiedAnchorShape at anchor
  have cap := capacity (by omega)
  have lim := quadlim f1
  interval_cases f <;> interval_cases q <;> simp_all <;> omega

end EFL13Geometry
