module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain10
public import EFL13.SixAnchors.Color10
@[expose] public section

namespace EFLSixAnchors

theorem row10 : RowColorable 283362455591288508318308 := by
  intro F lin fixed sizes
  have subset : core10.all (· ∈ EFLOuter.unpack 16 283362455591288508318308) = true := by decide +kernel
  exact rootColor10 F lin (cover10 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
