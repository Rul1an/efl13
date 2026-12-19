module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain25
public import EFL13.SixAnchors.Color25
@[expose] public section

namespace EFLSixAnchors

theorem row25 : RowColorable 283362455605032403419729 := by
  intro F lin fixed sizes
  have subset : core25.all (· ∈ EFLOuter.unpack 16 283362455605032403419729) = true := by decide +kernel
  exact rootColor25 F lin (cover25 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
