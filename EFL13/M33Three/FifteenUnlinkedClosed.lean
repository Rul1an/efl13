module
public import EFL13.M33Three.FifteenPalette.Conclusion
public import EFL13.M33Three.FifteenPhysicalPalette
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion

/-- The three-matching boundary branch of the pure 48-line profile on the original points. -/
theorem fifteen_unlinked_colourable {Q : Family} (lin : Linear Q) (cover : Covers Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 15)
    (apart : ¬ Linked Q 3) : Colorable Q :=
  FifteenPalette.physical_of_book FifteenPalette.common_palette lin cover sz cap t apart

theorem fifteen_from_linked {Q : Family} (lin : Linear Q) (cover : Covers Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 15)
    (remaining : Linked Q 3 → Colorable Q) : Colorable Q := by
  by_cases linked : Linked Q 3
  · exact remaining linked
  · exact fifteen_unlinked_colourable lin cover sz cap t linked

end EFL13M33Three.Outside
