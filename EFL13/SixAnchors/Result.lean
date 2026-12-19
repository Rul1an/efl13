module
public import EFL13.SixAnchors.Row00
public import EFL13.SixAnchors.Row01
public import EFL13.SixAnchors.Row02
public import EFL13.SixAnchors.Row03
public import EFL13.SixAnchors.Row04
public import EFL13.SixAnchors.Row05
public import EFL13.SixAnchors.Row06
public import EFL13.SixAnchors.Row07
public import EFL13.SixAnchors.Row08
public import EFL13.SixAnchors.Row09
public import EFL13.SixAnchors.Row10
public import EFL13.SixAnchors.Row11
public import EFL13.SixAnchors.Row12
public import EFL13.SixAnchors.Row13
public import EFL13.SixAnchors.Row14
public import EFL13.SixAnchors.Row15
public import EFL13.SixAnchors.Row16
public import EFL13.SixAnchors.Row17
public import EFL13.SixAnchors.Row18
public import EFL13.SixAnchors.Row19
public import EFL13.SixAnchors.Row20
public import EFL13.SixAnchors.Row21
public import EFL13.SixAnchors.Row22
public import EFL13.SixAnchors.Row23
public import EFL13.SixAnchors.Row24
public import EFL13.SixAnchors.Row25
public import EFL13.SixAnchors.Row26
public import EFL13.SixAnchors.Row27
public import EFL13.SixAnchors.Row28
public import EFL13.SixAnchors.Row29
public import EFL13.SixAnchors.Row30
public import EFL13.SixAnchors.Row31
public import EFL13.SixAnchors.Row32
public import EFL13.SixAnchors.Cover
@[expose] public section

namespace EFLSixAnchors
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
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row18
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row19
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row20
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row21
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row22
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row23
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row24
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row25
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row26
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row27
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row28
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row29
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row30
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row31
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ row32
  exact False.elim (List.not_mem_nil h)

/-- Every 13-point linear family with at least six four-point lines is 13-colourable. -/
theorem six_quads_colorable {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (enough : 6 ≤ count Q 4) : Colorable Q :=
  six_from_rows size linear enough all_rows

end EFLSixAnchors
