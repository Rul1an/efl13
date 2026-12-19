module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_30
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_30_0 : D7_30_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_30_1 : D7_30_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_30_2 : D7_30_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_30_3 : D7_30_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_30 : D7_30.all EFLTable.quickFinal = true := by
  simp only [D7_30, EFLTable.Tab.all, k7_30_0, k7_30_1, k7_30_2, k7_30_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
