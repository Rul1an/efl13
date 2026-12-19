module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain22
public import EFL13.SixAnchors.Color22
@[expose] public section

namespace EFLSixAnchors

theorem row22 : RowColorable 283362454621989282529817 := by
  intro F lin fixed sizes
  have subset : core22.all (· ∈ EFLOuter.unpack 16 283362454621989282529817) = true := by decide +kernel
  exact rootColor22 F lin (cover22 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
