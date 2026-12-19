module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain20
public import EFL13.SixAnchors.Color20
@[expose] public section

namespace EFLSixAnchors

theorem row20 : RowColorable 283362454621997872988249 := by
  intro F lin fixed sizes
  have subset : core20.all (· ∈ EFLOuter.unpack 16 283362454621997872988249) = true := by decide +kernel
  exact rootColor20 F lin (cover20 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
