module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain13
public import EFL13.SixAnchors.Color13
@[expose] public section

namespace EFLSixAnchors

theorem row13 : RowColorable 283362454621991158775891 := by
  intro F lin fixed sizes
  have subset : core13.all (· ∈ EFLOuter.unpack 16 283362454621991158775891) = true := by decide +kernel
  exact rootColor13 F lin (cover13 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
