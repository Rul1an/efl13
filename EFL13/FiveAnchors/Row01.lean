module
public import EFL13.FiveAnchors.RowBase
public import EFL13.FiveAnchors.Domain01
public import EFL13.FiveAnchors.Color01
@[expose] public section

namespace EFLFiveAnchors

theorem row01 : RowColorable 34590143386473529956 := by
  intro F lin fixed sizes onlyCore
  have subset : core01.all (· ∈ EFLOuter.unpack 16 34590143386473529956) = true := by decide +kernel
  have back : (EFLOuter.unpack 16 34590143386473529956).all (· ∈ core01) = true := by decide +kernel
  exact rootColor01 F lin (cover01 F lin (EFLSixAnchors.transfer_core subset fixed) sizes
    (fun a ha four => of_decide_eq_true (List.all_eq_true.mp back a (onlyCore a ha four))))

end EFLFiveAnchors
