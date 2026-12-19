module
public import EFL13.SparseBounds
public import EFL13.EvenLines
@[expose] public section

namespace EFL13Geometry

def lowParity (m t q f : ℕ) : Prop :=
  (0 < q → t + f + 5 ≤ m) ∧ (t + f < m → t + f + 3 ≤ m)

def LowResidual (Q : Family) : Prop :=
  SparseBounds Q ∧ (Q.card ≤ 32 → lowParity Q.card (count Q 3) (count Q 4) (count Q 5))

theorem low_profile_step (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q)
    (cap : Q.card ≤ 32 → ∀ L ∈ Q, L.card ≤ 5)
    (anchor : Q.card ≤ 26 → ∃ A ∈ Q, 5 ≤ A.card) :
    EFL13Completion.Colorable Q ∨ LowResidual Q := by
  rcases sparse_profile_step Q size linear cover cap anchor with done | residual
  · exact Or.inl done
  · exact Or.inr ⟨residual, fun low => even_capacity size linear cover (cap low)⟩

end EFL13Geometry
