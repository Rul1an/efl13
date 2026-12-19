module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain00
public import EFL13.SixAnchors.Color00
@[expose] public section

namespace EFLSixAnchors

theorem row00 : RowColorable 283362455611628667961932 := by
  intro F lin fixed sizes
  have subset : core00.all (· ∈ EFLOuter.unpack 16 283362455611628667961932) = true := by decide +kernel
  exact rootColor00 F lin (cover00 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
