module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain24
public import EFL13.SixAnchors.Color24
@[expose] public section

namespace EFLSixAnchors

theorem row24 : RowColorable 283362454622053573165729 := by
  intro F lin fixed sizes
  have subset : core24.all (· ∈ EFLOuter.unpack 16 283362454622053573165729) = true := by decide +kernel
  exact rootColor24 F lin (cover24 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
