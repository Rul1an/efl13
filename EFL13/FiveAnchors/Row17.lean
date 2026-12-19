module
public import EFL13.FiveAnchors.RowBase
public import EFL13.FiveAnchors.Domain17
public import EFL13.FiveAnchors.Color17
@[expose] public section

namespace EFLFiveAnchors

theorem row17 : RowColorable 34590143369831547027 := by
  intro F lin fixed sizes onlyCore
  have subset : core17.all (· ∈ EFLOuter.unpack 16 34590143369831547027) = true := by decide +kernel
  have back : (EFLOuter.unpack 16 34590143369831547027).all (· ∈ core17) = true := by decide +kernel
  exact rootColor17 F lin (cover17 F lin (EFLSixAnchors.transfer_core subset fixed) sizes
    (fun a ha four => of_decide_eq_true (List.all_eq_true.mp back a (onlyCore a ha four))))

end EFLFiveAnchors
