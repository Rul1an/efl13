module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain28
public import EFL13.SixAnchors.Color28
@[expose] public section

namespace EFLSixAnchors

theorem row28 : RowColorable 283362455611628667945545 := by
  intro F lin fixed sizes
  have subset : core28.all (· ∈ EFLOuter.unpack 16 283362455611628667945545) = true := by decide +kernel
  exact rootColor28 F lin (cover28 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
