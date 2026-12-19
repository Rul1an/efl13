module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_113
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_113_0 : D7_113_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_113_1 : D7_113_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_113 : D7_113.all EFLTable.quickFinal = true := by
  simp only [D7_113, EFLTable.Tab.all, k7_113_0, k7_113_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
