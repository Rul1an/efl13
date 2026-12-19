module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_8
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_8_0 : D7_8_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_8_1 : D7_8_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_8_2 : D7_8_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_8_3 : D7_8_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_8 : D7_8.all EFLTable.quickFinal = true := by
  simp only [D7_8, EFLTable.Tab.all, k7_8_0, k7_8_1, k7_8_2, k7_8_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
