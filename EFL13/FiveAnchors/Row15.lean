module
public import EFL13.FiveAnchors.RowBase
public import EFL13.FiveAnchors.Domain15
public import EFL13.FiveAnchors.Color15
@[expose] public section

namespace EFLFiveAnchors

theorem row15 : RowColorable 34590143386472514179 := by
  intro F lin fixed sizes onlyCore
  have subset : core15.all (· ∈ EFLOuter.unpack 16 34590143386472514179) = true := by decide +kernel
  have back : (EFLOuter.unpack 16 34590143386472514179).all (· ∈ core15) = true := by decide +kernel
  exact rootColor15 F lin (cover15 F lin (EFLSixAnchors.transfer_core subset fixed) sizes
    (fun a ha four => of_decide_eq_true (List.all_eq_true.mp back a (onlyCore a ha four))))

end EFLFiveAnchors
