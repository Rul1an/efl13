module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_43
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_43_0 : D7_43_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_43_1 : D7_43_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_43_2 : D7_43_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_43_3 : D7_43_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_43 : D7_43.all EFLTable.quickFinal = true := by
  simp only [D7_43, EFLTable.Tab.all, k7_43_0, k7_43_1, k7_43_2, k7_43_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
