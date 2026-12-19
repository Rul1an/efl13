module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_18
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_18_0 : D7_18_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_18_1 : D7_18_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_18_2 : D7_18_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_18_3 : D7_18_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_18 : D7_18.all EFLTable.quickFinal = true := by
  simp only [D7_18, EFLTable.Tab.all, k7_18_0, k7_18_1, k7_18_2, k7_18_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
