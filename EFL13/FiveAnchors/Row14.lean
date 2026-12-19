module
public import EFL13.FiveAnchors.RowBase
public import EFL13.FiveAnchors.Domain14
public import EFL13.FiveAnchors.Color14
@[expose] public section

namespace EFLFiveAnchors

theorem row14 : RowColorable 34590143506473682051 := by
  intro F lin fixed sizes onlyCore
  have subset : core14.all (· ∈ EFLOuter.unpack 16 34590143506473682051) = true := by decide +kernel
  have back : (EFLOuter.unpack 16 34590143506473682051).all (· ∈ core14) = true := by decide +kernel
  exact rootColor14 F lin (cover14 F lin (EFLSixAnchors.transfer_core subset fixed) sizes
    (fun a ha four => of_decide_eq_true (List.all_eq_true.mp back a (onlyCore a ha four))))

end EFLFiveAnchors
