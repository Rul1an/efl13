module
public import EFL13.M33Three.SevenEnd
public import EFL13.M33Three.FiveBothEnd
@[expose] public section
namespace EFL13M33Three.Seven
open EFL13Geometry EFL13Completion Outside Outside.Regular
theorem cut {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (r : Last.Remainder Q) (no : ¬ Colorable Q) : Rest Q :=
  reduce (FiveBoth.cut lin t sz cap r no) (exclude lin t sz cap no)
theorem suffice {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (cov : Covers Q) (pending : Rest Q → Colorable Q) : Colorable Q := by
  by_contra no
  exact no (pending (cut lin t sz cap (Last.required lin sz cov cap t no) no))
end EFL13M33Three.Seven
