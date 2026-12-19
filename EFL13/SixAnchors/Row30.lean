module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain30
public import EFL13.SixAnchors.Color30
@[expose] public section

namespace EFLSixAnchors

theorem row30 : RowColorable 283362454621989277704298 := by
  intro F lin fixed sizes
  have subset : core30.all (· ∈ EFLOuter.unpack 16 283362454621989277704298) = true := by decide +kernel
  exact rootColor30 F lin (cover30 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
