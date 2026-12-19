module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_108
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_108_0 : D7_108_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_108_1 : D7_108_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_108 : D7_108.all EFLTable.quickFinal = true := by
  simp only [D7_108, EFLTable.Tab.all, k7_108_0, k7_108_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
