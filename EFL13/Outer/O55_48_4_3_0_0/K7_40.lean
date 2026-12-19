module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_40
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_40_0 : D7_40_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_40_1 : D7_40_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_40 : D7_40.all EFLTable.quickFinal = true := by
  simp only [D7_40, EFLTable.Tab.all, k7_40_0, k7_40_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
