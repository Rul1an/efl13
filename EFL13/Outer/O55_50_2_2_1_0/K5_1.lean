module
public import EFL13.Outer.OuterFinal
public import EFL13.Outer.O55_50_2_2_1_0.D5_1
@[expose] public section
namespace EFLOuter.O55_50_2_2_1_0
open EFLOuter

theorem k5_1_0 : D5_1_0.all finalOK = true := by decide +kernel

theorem k5_1_1 : D5_1_1.all finalOK = true := by decide +kernel

theorem k5_1 : D5_1.all finalOK = true := by
  simp only [D5_1, Tab.all, k5_1_0, k5_1_1, Bool.and_self]

end EFLOuter.O55_50_2_2_1_0
