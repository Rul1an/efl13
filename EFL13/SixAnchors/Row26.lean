module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain26
public import EFL13.SixAnchors.Color26
@[expose] public section

namespace EFLSixAnchors

theorem row26 : RowColorable 283362455603932900197641 := by
  intro F lin fixed sizes
  have subset : core26.all (· ∈ EFLOuter.unpack 16 283362455603932900197641) = true := by decide +kernel
  exact rootColor26 F lin (cover26 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
