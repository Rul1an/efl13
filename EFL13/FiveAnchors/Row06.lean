module
public import EFL13.FiveAnchors.RowBase
public import EFL13.FiveAnchors.Domain06
public import EFL13.FiveAnchors.Color06
@[expose] public section

namespace EFLFiveAnchors

theorem row06 : RowColorable 34590143507278890130 := by
  intro F lin fixed sizes onlyCore
  have subset : core06.all (· ∈ EFLOuter.unpack 16 34590143507278890130) = true := by decide +kernel
  have back : (EFLOuter.unpack 16 34590143507278890130).all (· ∈ core06) = true := by decide +kernel
  exact rootColor06 F lin (cover06 F lin (EFLSixAnchors.transfer_core subset fixed) sizes
    (fun a ha four => of_decide_eq_true (List.all_eq_true.mp back a (onlyCore a ha four))))

end EFLFiveAnchors
