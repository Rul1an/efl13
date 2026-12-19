module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_28
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_28_0 : D7_28_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_28_1 : D7_28_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_28_2 : D7_28_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_28_3 : D7_28_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_28 : D7_28.all EFLTable.quickFinal = true := by
  simp only [D7_28, EFLTable.Tab.all, k7_28_0, k7_28_1, k7_28_2, k7_28_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
