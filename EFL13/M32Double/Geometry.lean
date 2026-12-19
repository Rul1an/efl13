module
public import EFL13.M32Double.Case15585
public import EFL13.M32Double.Case2829
public import EFL13.M30Two.Model
@[expose] public section

namespace EFLM32Double
open EFL13Geometry EFLRestColours EFLM30Mixed EFLM30Two.Placement
def GraphOK (D : Family) := ∀ Q : Family, EFLLeeg15.Lineair Q → (∀ L ∈ Q, L.card ≤ 4) →
  count Q 4 = 2 → count Q 3 ≤ 18 → EFLMixedPairs.pairs Q = D → EFL13Completion.Colorable Q

theorem from_pairs (es : List Nat) (qs : List (List Nat)) (ok : ∀ q ∈ qs, Sol (es ++ q))
    (sub : available es ⊆ qs.map (es ++ ·)) : GraphOK (rawFamily es) := by
  intro Q g cap q2 few eq
  obtain ⟨k,km,h⟩ := EFLM30Two.Placement.complete g cap eq q2
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp (sub km)
  exact ok q m Q g h few

set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem exception2829 : GraphOK (rawFamily Case2829.edges) :=
  from_pairs _ _ Case2829.checked (by decide +kernel)
theorem exception15585 : GraphOK (rawFamily Case15585.edges) :=
  from_pairs _ _ Case15585.checked (by decide +kernel)
end EFLM32Double
