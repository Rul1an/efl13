module
public import EFL13.Outer.Small
public import EFL13.Outer.O61_54_6_1_0_0.D7_1
@[expose] public section
namespace EFLOuter.O61_54_6_1_0_0

theorem k7_1_0 : D7_1_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_1_1 : D7_1_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_1_2 : D7_1_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_1_3 : D7_1_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_1 : D7_1.all EFLTable.quickFinal = true := by
  simp only [D7_1, EFLTable.Tab.all, k7_1_0, k7_1_1, k7_1_2, k7_1_3, Bool.and_self]

end EFLOuter.O61_54_6_1_0_0
