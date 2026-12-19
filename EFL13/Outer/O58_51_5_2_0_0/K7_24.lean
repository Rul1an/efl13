module
public import EFL13.Outer.Small
public import EFL13.Outer.O58_51_5_2_0_0.D7_24
@[expose] public section
namespace EFLOuter.O58_51_5_2_0_0

theorem k7_24_0 : D7_24_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_24_1 : D7_24_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_24_2 : D7_24_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_24_3 : D7_24_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_24 : D7_24.all EFLTable.quickFinal = true := by
  simp only [D7_24, EFLTable.Tab.all, k7_24_0, k7_24_1, k7_24_2, k7_24_3, Bool.and_self]

end EFLOuter.O58_51_5_2_0_0
