module
public import EFL13.QuadResidual
public import EFL13.DrieVijven19
@[expose] public section

namespace EFL13Geometry

/-- Conditions still required of a low exceptional signature. -/
def lowRemainder (m p t q f : ℕ) : Prop :=
  sparseShape m t q f ∧ lowParity m t q f ∧ q * (5-q) ≤ 2*p ∧
  ¬ (p = 0 ∧ q = 0 ∧ f = 3)

def OuterResidual (Q : Family) : Prop :=
  Q.card ≤ 32 → lowRemainder Q.card (count Q 2) (count Q 3) (count Q 4) (count Q 5)

theorem low_cases (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q)
    (cap : Q.card ≤ 32 → ∀ L ∈ Q, L.card ≤ 5)
    (anchor : Q.card ≤ 26 → ∃ A ∈ Q, 5 ≤ A.card) :
    EFL13Completion.Colorable Q ∨ OuterResidual Q := by
  rcases quad_profile_step Q size linear cover cap anchor with done | residual
  · exact Or.inl done
  by_cases low : Q.card ≤ 32
  · by_cases tri : count Q 2 = 0 ∧ count Q 4 = 0 ∧ count Q 5 = 3
    · exact Or.inl (m19_t16_f3_colorable linear size (cap low) tri.1 tri.2.1 tri.2.2)
    · exact Or.inr (fun _ => ⟨residual.1.1 low, residual.1.2 low, residual.2 low, tri⟩)
  · exact Or.inr (fun h => (low h).elim)

end EFL13Geometry
