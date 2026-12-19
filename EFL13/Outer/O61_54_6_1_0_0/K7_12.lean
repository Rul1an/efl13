module
public import EFL13.Outer.Small
public import EFL13.Outer.O61_54_6_1_0_0.D7_12
@[expose] public section
namespace EFLOuter.O61_54_6_1_0_0

theorem k7_12_0 : D7_12_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_12_1 : D7_12_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_12_2 : D7_12_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_12_3 : D7_12_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_12 : D7_12.all EFLTable.quickFinal = true := by
  simp only [D7_12, EFLTable.Tab.all, k7_12_0, k7_12_1, k7_12_2, k7_12_3, Bool.and_self]

end EFLOuter.O61_54_6_1_0_0
