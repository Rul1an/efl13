module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_54
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_54_0 : D7_54_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_54_1 : D7_54_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_54_2 : D7_54_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_54_3 : D7_54_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_54 : D7_54.all EFLTable.quickFinal = true := by
  simp only [D7_54, EFLTable.Tab.all, k7_54_0, k7_54_1, k7_54_2, k7_54_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
