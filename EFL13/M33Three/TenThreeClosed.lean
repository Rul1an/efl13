module
public import EFL13.M33Three.TenThreeAssemble
public import EFL13.M33Three.TenTripleAlign.Conclusion
public import EFL13.M33Three.TenTriplePalette.Conclusion

@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion

/-- All three-hub spaces in the unlinked pure 58-line branch are physically 13-colourable. -/
theorem ten_three_colourable {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (apart : ¬ Linked Q 2) (three : (highPoints Q 2).card=3) : Colorable Q :=
  TenSlots.physical_colour TenTripleAlign.normalize TenTriplePalette.all_coloured lin t sz cap apart three

theorem ten_unlinked_from_two {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (apart : ¬ Linked Q 2)
    (two : (∀ p, degree Q p ≤ 5) → (highPoints Q 2).card=2 → Colorable Q) : Colorable Q := by
  apply SixTripleStar.ten_from_at_most_five lin sz cap t
  intro low
  rcases ten_hub_count lin t apart low with h|h
  · exact two low h
  · exact ten_three_colourable lin t sz cap apart h
end EFL13M33Three.Outside
