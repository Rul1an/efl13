module
public import EFL13.FiveAnchors.RowBase
public import EFL13.FiveAnchors.Domain07
public import EFL13.FiveAnchors.Color07
@[expose] public section

namespace EFLFiveAnchors

theorem row07 : RowColorable 34590143369831547538 := by
  intro F lin fixed sizes onlyCore
  have subset : core07.all (· ∈ EFLOuter.unpack 16 34590143369831547538) = true := by decide +kernel
  have back : (EFLOuter.unpack 16 34590143369831547538).all (· ∈ core07) = true := by decide +kernel
  exact rootColor07 F lin (cover07 F lin (EFLSixAnchors.transfer_core subset fixed) sizes
    (fun a ha four => of_decide_eq_true (List.all_eq_true.mp back a (onlyCore a ha four))))

end EFLFiveAnchors
