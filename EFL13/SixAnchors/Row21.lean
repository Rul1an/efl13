module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain21
public import EFL13.SixAnchors.Color21
@[expose] public section

namespace EFLSixAnchors

theorem row21 : RowColorable 283362455594587042972770 := by
  intro F lin fixed sizes
  have subset : core21.all (· ∈ EFLOuter.unpack 16 283362455594587042972770) = true := by decide +kernel
  exact rootColor21 F lin (cover21 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
