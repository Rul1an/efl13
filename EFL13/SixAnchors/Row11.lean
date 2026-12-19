module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain11
public import EFL13.SixAnchors.Color11
@[expose] public section

namespace EFLSixAnchors

theorem row11 : RowColorable 283362455600084601340564 := by
  intro F lin fixed sizes
  have subset : core11.all (· ∈ EFLOuter.unpack 16 283362455600084601340564) = true := by decide +kernel
  exact rootColor11 F lin (cover11 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
