module
public import EFL13.C1Branch
public import EFL13.C0Branch
public import EFL13.C7Branch
public import EFL13.C9Branch
@[expose] public section

namespace EFL13Geometry

/-- Dispatch the three census categories directly on the original space. -/
theorem color_after_known_census {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q)
    (remaining : ¬ hasC9Anchor Q → ¬ knownC7Space Q → ¬ censusC7Space20 Q →
      ¬ hasC0Anchor Q → ¬ hasSmallC1Reserve Q → EFL13Completion.Colorable Q) : EFL13Completion.Colorable Q := by
  by_cases c1 : hasSmallC1Reserve Q
  · exact color_of_small_c1 size linear cover c1
  by_cases zero : hasC0Anchor Q
  · exact color_of_c0_anchor size linear cover zero
  by_cases c7 : knownC7Space Q
  · exact color_of_known_c7 c7
  have census : ¬ censusC7Space20 Q := fun h => c7 (c7_census_in_orbits size linear cover h)
  exact color_by_c9_or_remainder size linear cover (fun nc9 => remaining nc9 c7 census zero c1)

end EFL13Geometry
