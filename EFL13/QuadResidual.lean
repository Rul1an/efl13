module
public import EFL13.SparseParity
public import EFL13.QuadParity
@[expose] public section

namespace EFL13Geometry

def QuadResidual (Q : Family) : Prop :=
  LowResidual Q ∧ (Q.card ≤ 32 → count Q 4 * (5 - count Q 4) ≤ 2 * count Q 2)

theorem quad_profile_step (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q)
    (cap : Q.card ≤ 32 → ∀ L ∈ Q, L.card ≤ 5)
    (anchor : Q.card ≤ 26 → ∃ A ∈ Q, 5 ≤ A.card) :
    EFL13Completion.Colorable Q ∨ QuadResidual Q := by
  rcases low_profile_step Q size linear cover cap anchor with done | residual
  · exact Or.inl done
  · exact Or.inr ⟨residual, fun low => quad_pair_bound ⟨size,linear,cover⟩ (cap low)⟩

end EFL13Geometry
