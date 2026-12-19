module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain12
public import EFL13.SixAnchors.Color12
@[expose] public section

namespace EFLSixAnchors

theorem row12 : RowColorable 283362454621991157792867 := by
  intro F lin fixed sizes
  have subset : core12.all (· ∈ EFLOuter.unpack 16 283362454621991157792867) = true := by decide +kernel
  exact rootColor12 F lin (cover12 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
