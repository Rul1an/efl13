module
public import EFL13.FiveAnchors.RowBase
public import EFL13.FiveAnchors.Domain08
public import EFL13.FiveAnchors.Color08
@[expose] public section

namespace EFLFiveAnchors

theorem row08 : RowColorable 34590143503990654120 := by
  intro F lin fixed sizes onlyCore
  have subset : core08.all (· ∈ EFLOuter.unpack 16 34590143503990654120) = true := by decide +kernel
  have back : (EFLOuter.unpack 16 34590143503990654120).all (· ∈ core08) = true := by decide +kernel
  exact rootColor08 F lin (cover08 F lin (EFLSixAnchors.transfer_core subset fixed) sizes
    (fun a ha four => of_decide_eq_true (List.all_eq_true.mp back a (onlyCore a ha four))))

end EFLFiveAnchors
