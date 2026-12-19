module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain07
public import EFL13.SixAnchors.Color07
@[expose] public section

namespace EFLSixAnchors

theorem row07 : RowColorable 283361697923789633176032 := by
  intro F lin fixed sizes
  have subset : core07.all (· ∈ EFLOuter.unpack 16 283361697923789633176032) = true := by decide +kernel
  exact rootColor07 F lin (cover07 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
