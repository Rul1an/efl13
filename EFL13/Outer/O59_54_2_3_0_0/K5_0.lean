module
public import EFL13.Outer.OuterFinal
public import EFL13.Outer.O59_54_2_3_0_0.D5_0
@[expose] public section
namespace EFLOuter.O59_54_2_3_0_0
open EFLOuter

theorem k5_0_0 : D5_0_0.all finalOK = true := by decide +kernel

theorem k5_0_1 : D5_0_1.all finalOK = true := by decide +kernel

theorem k5_0_2 : D5_0_2.all finalOK = true := by decide +kernel

theorem k5_0_3 : D5_0_3.all finalOK = true := by decide +kernel

theorem k5_0 : D5_0.all finalOK = true := by
  simp only [D5_0, Tab.all, k5_0_0, k5_0_1, k5_0_2, k5_0_3, Bool.and_self]

end EFLOuter.O59_54_2_3_0_0
