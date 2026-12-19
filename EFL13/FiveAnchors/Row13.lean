module
public import EFL13.FiveAnchors.RowBase
public import EFL13.FiveAnchors.Domain13
public import EFL13.FiveAnchors.Color13
@[expose] public section

namespace EFLFiveAnchors

theorem row13 : RowColorable 34590143386473300547 := by
  intro F lin fixed sizes onlyCore
  have subset : core13.all (· ∈ EFLOuter.unpack 16 34590143386473300547) = true := by decide +kernel
  have back : (EFLOuter.unpack 16 34590143386473300547).all (· ∈ core13) = true := by decide +kernel
  exact rootColor13 F lin (cover13 F lin (EFLSixAnchors.transfer_core subset fixed) sizes
    (fun a ha four => of_decide_eq_true (List.all_eq_true.mp back a (onlyCore a ha four))))

end EFLFiveAnchors
