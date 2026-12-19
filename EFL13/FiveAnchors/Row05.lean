module
public import EFL13.FiveAnchors.RowBase
public import EFL13.FiveAnchors.Domain05
public import EFL13.FiveAnchors.Color05
@[expose] public section

namespace EFLFiveAnchors

theorem row05 : RowColorable 34590143506071028904 := by
  intro F lin fixed sizes onlyCore
  have subset : core05.all (· ∈ EFLOuter.unpack 16 34590143506071028904) = true := by decide +kernel
  have back : (EFLOuter.unpack 16 34590143506071028904).all (· ∈ core05) = true := by decide +kernel
  exact rootColor05 F lin (cover05 F lin (EFLSixAnchors.transfer_core subset fixed) sizes
    (fun a ha four => of_decide_eq_true (List.all_eq_true.mp back a (onlyCore a ha four))))

end EFLFiveAnchors
