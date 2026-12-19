module
public import EFL13.FiveAnchors.RowBase
public import EFL13.FiveAnchors.Domain09
public import EFL13.FiveAnchors.Color09
@[expose] public section

namespace EFLFiveAnchors

theorem row09 : RowColorable 34590143386473529863 := by
  intro F lin fixed sizes onlyCore
  have subset : core09.all (· ∈ EFLOuter.unpack 16 34590143386473529863) = true := by decide +kernel
  have back : (EFLOuter.unpack 16 34590143386473529863).all (· ∈ core09) = true := by decide +kernel
  exact rootColor09 F lin (cover09 F lin (EFLSixAnchors.transfer_core subset fixed) sizes
    (fun a ha four => of_decide_eq_true (List.all_eq_true.mp back a (onlyCore a ha four))))

end EFLFiveAnchors
