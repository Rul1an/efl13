module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_32
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_32_0 : D7_32_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_32_1 : D7_32_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_32_2 : D7_32_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_32_3 : D7_32_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_32 : D7_32.all EFLTable.quickFinal = true := by
  simp only [D7_32, EFLTable.Tab.all, k7_32_0, k7_32_1, k7_32_2, k7_32_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
