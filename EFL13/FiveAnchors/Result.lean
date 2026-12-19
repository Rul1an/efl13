module
public import EFL13.FiveAnchors.Row00
public import EFL13.FiveAnchors.Row01
public import EFL13.FiveAnchors.Row02
public import EFL13.FiveAnchors.Row03
public import EFL13.FiveAnchors.Row04
public import EFL13.FiveAnchors.Row05
public import EFL13.FiveAnchors.Row06
public import EFL13.FiveAnchors.Row07
public import EFL13.FiveAnchors.Row08
public import EFL13.FiveAnchors.Row09
public import EFL13.FiveAnchors.Row10
public import EFL13.FiveAnchors.Row11
public import EFL13.FiveAnchors.Row12
public import EFL13.FiveAnchors.Row13
public import EFL13.FiveAnchors.Row14
public import EFL13.FiveAnchors.Row15
public import EFL13.FiveAnchors.Row16
public import EFL13.FiveAnchors.Row17
public import EFL13.FiveAnchors.Cover
public import EFL13.SixAnchors.Result
@[expose] public section

namespace EFLFiveAnchors
open EFL13Geometry EFL13Completion

theorem all_rows (c : Nat) (h : c ∈ coreCodes) : RowColorable c := by
  unfold coreCodes at h
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row00
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row01
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row02
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row03
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row04
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row05
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row06
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row07
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row08
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row09
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row10
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row11
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row12
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row13
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row14
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row15
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row16
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row17
  exact False.elim (List.not_mem_nil h)

/-- Every 13-point linear family with at least five four-point lines is 13-colourable. -/
theorem five_quads_colorable {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (enough : 5 ≤ count Q 4) : Colorable Q := by
  by_cases sixth : 6 ≤ count Q 4
  · exact EFLSixAnchors.six_quads_colorable size linear sixth
  · exact five_from_rows size linear enough (Nat.lt_of_not_ge sixth) all_rows

end EFLFiveAnchors
