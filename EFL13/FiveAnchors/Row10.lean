module
public import EFL13.FiveAnchors.RowBase
public import EFL13.FiveAnchors.Domain10
public import EFL13.FiveAnchors.Color10
@[expose] public section

namespace EFLFiveAnchors

theorem row10 : RowColorable 34590143386474349315 := by
  intro F lin fixed sizes onlyCore
  have subset : core10.all (· ∈ EFLOuter.unpack 16 34590143386474349315) = true := by decide +kernel
  have back : (EFLOuter.unpack 16 34590143386474349315).all (· ∈ core10) = true := by decide +kernel
  exact rootColor10 F lin (cover10 F lin (EFLSixAnchors.transfer_core subset fixed) sizes
    (fun a ha four => of_decide_eq_true (List.all_eq_true.mp back a (onlyCore a ha four))))

end EFLFiveAnchors
