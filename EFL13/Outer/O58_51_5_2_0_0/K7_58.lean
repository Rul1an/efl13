module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_58
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_58_0 : D7_58_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_58_1 : D7_58_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_58_2 : D7_58_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_58_3 : D7_58_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_58 : D7_58.all EFLTable.quickFinal = true := by
  simp only [D7_58, EFLTable.Tab.all, k7_58_0, k7_58_1, k7_58_2, k7_58_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
