module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_21
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_21_0 : D7_21_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_21_1 : D7_21_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_21_2 : D7_21_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_21_3 : D7_21_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_21 : D7_21.all EFLTable.quickFinal = true := by
  simp only [D7_21, EFLTable.Tab.all, k7_21_0, k7_21_1, k7_21_2, k7_21_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
