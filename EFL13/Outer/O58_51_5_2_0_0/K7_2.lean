module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_2
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_2_0 : D7_2_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_2_1 : D7_2_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_2_2 : D7_2_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_2_3 : D7_2_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_2 : D7_2.all EFLTable.quickFinal = true := by
  simp only [D7_2, EFLTable.Tab.all, k7_2_0, k7_2_1, k7_2_2, k7_2_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
