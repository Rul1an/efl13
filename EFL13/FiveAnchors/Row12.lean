module
public import EFL13.FiveAnchors.RowBase
public import EFL13.FiveAnchors.Domain12
public import EFL13.FiveAnchors.Color12
@[expose] public section

namespace EFLFiveAnchors

theorem row12 : RowColorable 34590143386481689859 := by
  intro F lin fixed sizes onlyCore
  have subset : core12.all (· ∈ EFLOuter.unpack 16 34590143386481689859) = true := by decide +kernel
  have back : (EFLOuter.unpack 16 34590143386481689859).all (· ∈ core12) = true := by decide +kernel
  exact rootColor12 F lin (cover12 F lin (EFLSixAnchors.transfer_core subset fixed) sizes
    (fun a ha four => of_decide_eq_true (List.all_eq_true.mp back a (onlyCore a ha four))))

end EFLFiveAnchors
