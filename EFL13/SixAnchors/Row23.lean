module
public import EFL13.SixAnchors.RowBase
public import EFL13.SixAnchors.Domain23
public import EFL13.SixAnchors.Color23
@[expose] public section

namespace EFLSixAnchors

theorem row23 : RowColorable 283362454622058003382881 := by
  intro F lin fixed sizes
  have subset : core23.all (· ∈ EFLOuter.unpack 16 283362454622058003382881) = true := by decide +kernel
  exact rootColor23 F lin (cover23 F lin (transfer_core subset fixed) sizes)

end EFLSixAnchors
