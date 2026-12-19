module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain14
public import EFL13.SixAnchors.Color14
@[expose] public section

namespace EFLSixAnchors

theorem row14 : RowColorable 283362455591288508318284 := by
  intro F lin fixed sizes
  have subset : core14.all (· ∈ EFLOuter.unpack 16 283362455591288508318284) = true := by decide +kernel
  exact rootColor14 F lin (cover14 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
