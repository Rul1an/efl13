module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_50
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_50_0 : D7_50_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_50_1 : D7_50_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_50_2 : D7_50_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_50_3 : D7_50_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_50 : D7_50.all EFLTable.quickFinal = true := by
  simp only [D7_50, EFLTable.Tab.all, k7_50_0, k7_50_1, k7_50_2, k7_50_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
