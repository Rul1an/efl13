module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain05
public import EFL13.SixAnchors.Color05
@[expose] public section

namespace EFLSixAnchors

theorem row05 : RowColorable 283362454621997868843094 := by
  intro F lin fixed sizes
  have subset : core05.all (· ∈ EFLOuter.unpack 16 283362454621997868843094) = true := by decide +kernel
  exact rootColor05 F lin (cover05 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
