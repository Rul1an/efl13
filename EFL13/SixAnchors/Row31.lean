module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain31
public import EFL13.SixAnchors.Color31
@[expose] public section

namespace EFLSixAnchors

theorem row31 : RowColorable 283362454621986861785230 := by
  intro F lin fixed sizes
  have subset : core31.all (· ∈ EFLOuter.unpack 16 283362454621986861785230) = true := by decide +kernel
  exact rootColor31 F lin (cover31 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
