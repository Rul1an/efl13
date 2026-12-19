module
public import EFL13.M33Three.SixStarNormalize
public import EFL13.M33Three.SixStarPlaced
@[expose] public section
namespace SixTripleStar
open EFL13Geometry EFL13Completion EFL13M33Three.Outside Finset
theorem ten_triples_six_at_one_point {Q : Family}
    (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (ten : count Q 3 = 10) (hub : ∃ p, degree Q p = 6) : Colorable Q := by
  obtain ⟨p,hp⟩ := hub
  apply placed_six sz lin _ (six_start lin p hp)
  intro k hk
  by_cases eq : k = 3
  · subst k
    simpa [lens] using ten
  · have zero : Q.filter (fun L => L.card = k) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro L hl
      obtain ⟨hq,n⟩ := mem_filter.mp hl
      have := cap L hq
      omega
    simp [count,zero,lens,Ne.symm eq]
end SixTripleStar

namespace SixTripleStar
open EFL13Geometry EFL13Completion EFL13M33Three.Outside
/-- The remaining pure ten-triple search can impose the vertex bound five everywhere. -/
theorem ten_from_at_most_five {Q : Family}
    (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (ten : count Q 3 = 10) (rest : (∀ p, degree Q p ≤ 5) → Colorable Q) : Colorable Q := by
  by_cases h : ∀ p, degree Q p ≤ 5
  · exact rest h
  · push Not at h
    obtain ⟨p,hp⟩ := h
    have := degree_le_six lin p
    exact ten_triples_six_at_one_point lin sz cap ten ⟨p,by omega⟩
end SixTripleStar
