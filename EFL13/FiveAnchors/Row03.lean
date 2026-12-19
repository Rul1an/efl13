module
public import EFL13.FiveAnchors.RowBase
public import EFL13.FiveAnchors.Domain03
public import EFL13.FiveAnchors.Color03
@[expose] public section

namespace EFLFiveAnchors

theorem row03 : RowColorable 34590143386473530118 := by
  intro F lin fixed sizes onlyCore
  have subset : core03.all (· ∈ EFLOuter.unpack 16 34590143386473530118) = true := by decide +kernel
  have back : (EFLOuter.unpack 16 34590143386473530118).all (· ∈ core03) = true := by decide +kernel
  exact rootColor03 F lin (cover03 F lin (EFLSixAnchors.transfer_core subset fixed) sizes
    (fun a ha four => of_decide_eq_true (List.all_eq_true.mp back a (onlyCore a ha four))))

end EFLFiveAnchors
