module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_101
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_101_0 : D7_101_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_101_1 : D7_101_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_101 : D7_101.all EFLTable.quickFinal = true := by
  simp only [D7_101, EFLTable.Tab.all, k7_101_0, k7_101_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
