module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain04
public import EFL13.SixAnchors.Color04
@[expose] public section

namespace EFLSixAnchors

theorem row04 : RowColorable 283362454621991158759516 := by
  intro F lin fixed sizes
  have subset : core04.all (· ∈ EFLOuter.unpack 16 283362454621991158759516) = true := by decide +kernel
  exact rootColor04 F lin (cover04 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
