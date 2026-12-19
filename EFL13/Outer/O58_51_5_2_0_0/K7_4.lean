module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_4
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_4_0 : D7_4_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_4_1 : D7_4_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_4_2 : D7_4_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_4_3 : D7_4_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_4 : D7_4.all EFLTable.quickFinal = true := by
  simp only [D7_4, EFLTable.Tab.all, k7_4_0, k7_4_1, k7_4_2, k7_4_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
