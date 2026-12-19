module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_84
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_84_0 : D7_84_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_84_1 : D7_84_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_84 : D7_84.all EFLTable.quickFinal = true := by
  simp only [D7_84, EFLTable.Tab.all, k7_84_0, k7_84_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
