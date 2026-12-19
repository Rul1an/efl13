module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain06
public import EFL13.SixAnchors.Color06
@[expose] public section

namespace EFLSixAnchors

theorem row06 : RowColorable 283362455592937775530600 := by
  intro F lin fixed sizes
  have subset : core06.all (· ∈ EFLOuter.unpack 16 283362455592937775530600) = true := by decide +kernel
  exact rootColor06 F lin (cover06 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
