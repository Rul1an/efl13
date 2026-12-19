module
public import EFL13.FiveAnchors.RowBase
public import EFL13.FiveAnchors.Domain00
public import EFL13.FiveAnchors.Color00
@[expose] public section

namespace EFLFiveAnchors

theorem row00 : RowColorable 34590143386473529944 := by
  intro F lin fixed sizes onlyCore
  have subset : core00.all (· ∈ EFLOuter.unpack 16 34590143386473529944) = true := by decide +kernel
  have back : (EFLOuter.unpack 16 34590143386473529944).all (· ∈ core00) = true := by decide +kernel
  exact rootColor00 F lin (cover00 F lin (EFLSixAnchors.transfer_core subset fixed) sizes
    (fun a ha four => of_decide_eq_true (List.all_eq_true.mp back a (onlyCore a ha four))))

end EFLFiveAnchors
