module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_35
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_35_0 : D7_35_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_35_1 : D7_35_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_35_2 : D7_35_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_35_3 : D7_35_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_35 : D7_35.all EFLTable.quickFinal = true := by
  simp only [D7_35, EFLTable.Tab.all, k7_35_0, k7_35_1, k7_35_2, k7_35_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
