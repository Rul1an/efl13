module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain32
public import EFL13.SixAnchors.Color32
@[expose] public section

namespace EFLSixAnchors

theorem row32 : RowColorable 283361697923789633954272 := by
  intro F lin fixed sizes
  have subset : core32.all (· ∈ EFLOuter.unpack 16 283361697923789633954272) = true := by decide +kernel
  exact rootColor32 F lin (cover32 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
