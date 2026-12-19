module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain03
public import EFL13.SixAnchors.Color03
@[expose] public section

namespace EFLSixAnchors

theorem row03 : RowColorable 283362454622053707612938 := by
  intro F lin fixed sizes
  have subset : core03.all (· ∈ EFLOuter.unpack 16 283362454622053707612938) = true := by decide +kernel
  exact rootColor03 F lin (cover03 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
