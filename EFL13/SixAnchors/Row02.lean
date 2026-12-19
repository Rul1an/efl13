module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain02
public import EFL13.SixAnchors.Color02
@[expose] public section

namespace EFLSixAnchors

theorem row02 : RowColorable 283362455596236310643298 := by
  intro F lin fixed sizes
  have subset : core02.all (· ∈ EFLOuter.unpack 16 283362455596236310643298) = true := by decide +kernel
  exact rootColor02 F lin (cover02 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
