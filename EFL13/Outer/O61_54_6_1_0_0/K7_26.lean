module
public import EFL13.Outer.Small
public import EFL13.Outer.O61_54_6_1_0_0.D7_26
@[expose] public section
namespace EFLOuter.O61_54_6_1_0_0

theorem k7_26_0 : D7_26_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_26_1 : D7_26_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_26_2 : D7_26_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_26_3 : D7_26_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_26 : D7_26.all EFLTable.quickFinal = true := by
  simp only [D7_26, EFLTable.Tab.all, k7_26_0, k7_26_1, k7_26_2, k7_26_3, Bool.and_self]

end EFLOuter.O61_54_6_1_0_0
