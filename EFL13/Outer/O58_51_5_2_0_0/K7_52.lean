module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_52
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_52_0 : D7_52_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_52_1 : D7_52_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_52_2 : D7_52_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_52_3 : D7_52_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_52 : D7_52.all EFLTable.quickFinal = true := by
  simp only [D7_52, EFLTable.Tab.all, k7_52_0, k7_52_1, k7_52_2, k7_52_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
