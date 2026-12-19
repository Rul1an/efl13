module
public import EFL13.FiveAnchors.RowBase
public import EFL13.FiveAnchors.Domain02
public import EFL13.FiveAnchors.Color02
@[expose] public section

namespace EFLFiveAnchors

theorem row02 : RowColorable 34590143386473529940 := by
  intro F lin fixed sizes onlyCore
  have subset : core02.all (· ∈ EFLOuter.unpack 16 34590143386473529940) = true := by decide +kernel
  have back : (EFLOuter.unpack 16 34590143386473529940).all (· ∈ core02) = true := by decide +kernel
  exact rootColor02 F lin (cover02 F lin (EFLSixAnchors.transfer_core subset fixed) sizes
    (fun a ha four => of_decide_eq_true (List.all_eq_true.mp back a (onlyCore a ha four))))

end EFLFiveAnchors
