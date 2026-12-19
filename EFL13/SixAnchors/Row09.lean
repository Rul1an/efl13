module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain09
public import EFL13.SixAnchors.Color09
@[expose] public section

namespace EFLSixAnchors

theorem row09 : RowColorable 283362455600084601340516 := by
  intro F lin fixed sizes
  have subset : core09.all (· ∈ EFLOuter.unpack 16 283362455600084601340516) = true := by decide +kernel
  exact rootColor09 F lin (cover09 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
