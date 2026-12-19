module
public import EFL13.Outer8.HighSplit
@[expose] public section
namespace EFLOuter8
open EFLOuter8Keys
theorem sufficient18 (low : ∀ n ∈ remaining18, KeyOK n)
    (high : ∀ n ∈ highSpaces, CanonicalOK n) : ∀ n ∈ allSpaces, CanonicalOK n := by
  intro n hn
  by_cases lo : n ∈ lowSpaces
  · intro k _ geom pending
    have old := EFLOuter8Keys.reduce (four_more (low)) n lo k
    exact old (all_owner hn k geom) geom pending
  · exact high n (List.mem_filter.mpr ⟨hn,by simpa using lo⟩)

end EFLOuter8
