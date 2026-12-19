module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain17
public import EFL13.SixAnchors.Color17
@[expose] public section

namespace EFLSixAnchors

theorem row17 : RowColorable 283362454621989281882728 := by
  intro F lin fixed sizes
  have subset : core17.all (· ∈ EFLOuter.unpack 16 283362454621989281882728) = true := by decide +kernel
  exact rootColor17 F lin (cover17 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
