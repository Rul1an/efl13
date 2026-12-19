module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_5
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_5_0 : D7_5_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_5_1 : D7_5_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_5_2 : D7_5_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_5_3 : D7_5_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_5 : D7_5.all EFLTable.quickFinal = true := by
  simp only [D7_5, EFLTable.Tab.all, k7_5_0, k7_5_1, k7_5_2, k7_5_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
