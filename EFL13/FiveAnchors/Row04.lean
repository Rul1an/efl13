module
public import EFL13.FiveAnchors.RowBase
public import EFL13.FiveAnchors.Domain04
public import EFL13.FiveAnchors.Color04
@[expose] public section

namespace EFLFiveAnchors

theorem row04 : RowColorable 34590143386473529926 := by
  intro F lin fixed sizes onlyCore
  have subset : core04.all (· ∈ EFLOuter.unpack 16 34590143386473529926) = true := by decide +kernel
  have back : (EFLOuter.unpack 16 34590143386473529926).all (· ∈ core04) = true := by decide +kernel
  exact rootColor04 F lin (cover04 F lin (EFLSixAnchors.transfer_core subset fixed) sizes
    (fun a ha four => of_decide_eq_true (List.all_eq_true.mp back a (onlyCore a ha four))))

end EFLFiveAnchors
