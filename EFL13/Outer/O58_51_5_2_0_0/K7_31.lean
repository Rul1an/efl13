module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_31
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_31_0 : D7_31_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_31_1 : D7_31_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_31_2 : D7_31_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_31_3 : D7_31_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_31 : D7_31.all EFLTable.quickFinal = true := by
  simp only [D7_31, EFLTable.Tab.all, k7_31_0, k7_31_1, k7_31_2, k7_31_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
