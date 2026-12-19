module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_46
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_46_0 : D7_46_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_46_1 : D7_46_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_46_2 : D7_46_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_46_3 : D7_46_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_46 : D7_46.all EFLTable.quickFinal = true := by
  simp only [D7_46, EFLTable.Tab.all, k7_46_0, k7_46_1, k7_46_2, k7_46_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
