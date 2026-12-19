module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain01
public import EFL13.SixAnchors.Color01
@[expose] public section

namespace EFLSixAnchors

theorem row01 : RowColorable 283362455601733868782168 := by
  intro F lin fixed sizes
  have subset : core01.all (· ∈ EFLOuter.unpack 16 283362455601733868782168) = true := by decide +kernel
  exact rootColor01 F lin (cover01 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
