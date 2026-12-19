module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain18
public import EFL13.SixAnchors.Color18
@[expose] public section

namespace EFLSixAnchors

theorem row18 : RowColorable 283362454621989278384151 := by
  intro F lin fixed sizes
  have subset : core18.all (· ∈ EFLOuter.unpack 16 283362454621989278384151) = true := by decide +kernel
  exact rootColor18 F lin (cover18 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
