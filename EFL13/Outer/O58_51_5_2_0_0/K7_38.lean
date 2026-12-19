module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_38
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_38_0 : D7_38_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_38_1 : D7_38_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_38_2 : D7_38_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_38_3 : D7_38_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_38 : D7_38.all EFLTable.quickFinal = true := by
  simp only [D7_38, EFLTable.Tab.all, k7_38_0, k7_38_1, k7_38_2, k7_38_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
