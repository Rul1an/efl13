module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain27
public import EFL13.SixAnchors.Color27
@[expose] public section

namespace EFLSixAnchors

theorem row27 : RowColorable 283361697931486080410080 := by
  intro F lin fixed sizes
  have subset : core27.all (· ∈ EFLOuter.unpack 16 283361697931486080410080) = true := by decide +kernel
  exact rootColor27 F lin (cover27 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
