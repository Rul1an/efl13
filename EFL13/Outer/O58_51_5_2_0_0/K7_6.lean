module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_6
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_6_0 : D7_6_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_6_1 : D7_6_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_6_2 : D7_6_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_6_3 : D7_6_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_6 : D7_6.all EFLTable.quickFinal = true := by
  simp only [D7_6, EFLTable.Tab.all, k7_6_0, k7_6_1, k7_6_2, k7_6_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
