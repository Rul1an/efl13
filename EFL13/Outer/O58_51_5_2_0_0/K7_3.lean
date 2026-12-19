module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_3
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_3_0 : D7_3_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_3_1 : D7_3_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_3_2 : D7_3_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_3_3 : D7_3_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_3 : D7_3.all EFLTable.quickFinal = true := by
  simp only [D7_3, EFLTable.Tab.all, k7_3_0, k7_3_1, k7_3_2, k7_3_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
