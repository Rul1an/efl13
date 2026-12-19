module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain16
public import EFL13.SixAnchors.Color16
@[expose] public section

namespace EFLSixAnchors

theorem row16 : RowColorable 283362454622057398370920 := by
  intro F lin fixed sizes
  have subset : core16.all (· ∈ EFLOuter.unpack 16 283362454622057398370920) = true := by decide +kernel
  exact rootColor16 F lin (cover16 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
