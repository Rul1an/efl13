module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_125
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_125_0 : D7_125_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_125_1 : D7_125_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_125 : D7_125.all EFLTable.quickFinal = true := by
  simp only [D7_125, EFLTable.Tab.all, k7_125_0, k7_125_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
