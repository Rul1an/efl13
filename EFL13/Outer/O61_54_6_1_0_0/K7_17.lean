module
public import EFL13.Outer.Small
public import EFL13.Outer.O61_54_6_1_0_0.D7_17
@[expose] public section
namespace EFLOuter.O61_54_6_1_0_0

theorem k7_17_0 : D7_17_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_17_1 : D7_17_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_17_2 : D7_17_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_17_3 : D7_17_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_17 : D7_17.all EFLTable.quickFinal = true := by
  simp only [D7_17, EFLTable.Tab.all, k7_17_0, k7_17_1, k7_17_2, k7_17_3, Bool.and_self]

end EFLOuter.O61_54_6_1_0_0
