module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain29
public import EFL13.SixAnchors.Color29
@[expose] public section

namespace EFLSixAnchors

theorem row29 : RowColorable 283361697931486080344544 := by
  intro F lin fixed sizes
  have subset : core29.all (· ∈ EFLOuter.unpack 16 283361697931486080344544) = true := by decide +kernel
  exact rootColor29 F lin (cover29 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
