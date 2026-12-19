module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain15
public import EFL13.SixAnchors.Color15
@[expose] public section

namespace EFLSixAnchors

theorem row15 : RowColorable 283362455600084601339996 := by
  intro F lin fixed sizes
  have subset : core15.all (· ∈ EFLOuter.unpack 16 283362455600084601339996) = true := by decide +kernel
  exact rootColor15 F lin (cover15 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
