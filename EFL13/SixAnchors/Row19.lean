module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain19
public import EFL13.SixAnchors.Color19
@[expose] public section

namespace EFLSixAnchors

theorem row19 : RowColorable 283362454622053507105954 := by
  intro F lin fixed sizes
  have subset : core19.all (· ∈ EFLOuter.unpack 16 283362454622053507105954) = true := by decide +kernel
  exact rootColor19 F lin (cover19 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
