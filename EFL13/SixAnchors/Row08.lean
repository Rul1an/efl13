module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain08
public import EFL13.SixAnchors.Color08
@[expose] public section

namespace EFLSixAnchors

theorem row08 : RowColorable 283362455584691438551640 := by
  intro F lin fixed sizes
  have subset : core08.all (· ∈ EFLOuter.unpack 16 283362455584691438551640) = true := by decide +kernel
  exact rootColor08 F lin (cover08 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
