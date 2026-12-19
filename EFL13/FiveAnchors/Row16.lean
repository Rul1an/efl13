module
public import EFL13.FiveAnchors.RowBase
public import EFL13.FiveAnchors.Domain16
public import EFL13.FiveAnchors.Color16
@[expose] public section

namespace EFLFiveAnchors

theorem row16 : RowColorable 34590143374871168292 := by
  intro F lin fixed sizes onlyCore
  have subset : core16.all (· ∈ EFLOuter.unpack 16 34590143374871168292) = true := by decide +kernel
  have back : (EFLOuter.unpack 16 34590143374871168292).all (· ∈ core16) = true := by decide +kernel
  exact rootColor16 F lin (cover16 F lin (EFLSixAnchors.transfer_core subset fixed) sizes
    (fun a ha four => of_decide_eq_true (List.all_eq_true.mp back a (onlyCore a ha four))))

end EFLFiveAnchors
