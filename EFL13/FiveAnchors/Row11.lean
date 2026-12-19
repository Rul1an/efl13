module
public import EFL13.FiveAnchors.RowBase
public import EFL13.FiveAnchors.Domain11
public import EFL13.FiveAnchors.Color11
@[expose] public section

namespace EFLFiveAnchors

theorem row11 : RowColorable 34590143386474349187 := by
  intro F lin fixed sizes onlyCore
  have subset : core11.all (· ∈ EFLOuter.unpack 16 34590143386474349187) = true := by decide +kernel
  have back : (EFLOuter.unpack 16 34590143386474349187).all (· ∈ core11) = true := by decide +kernel
  exact rootColor11 F lin (cover11 F lin (EFLSixAnchors.transfer_core subset fixed) sizes
    (fun a ha four => of_decide_eq_true (List.all_eq_true.mp back a (onlyCore a ha four))))

end EFLFiveAnchors
