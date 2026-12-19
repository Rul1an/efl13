module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_13
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_13_0 : D7_13_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_13_1 : D7_13_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_13_2 : D7_13_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_13_3 : D7_13_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_13 : D7_13.all EFLTable.quickFinal = true := by
  simp only [D7_13, EFLTable.Tab.all, k7_13_0, k7_13_1, k7_13_2, k7_13_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
