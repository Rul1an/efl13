module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_0
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_0_0 : D7_0_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_0_1 : D7_0_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_0 : D7_0.all EFLTable.quickFinal = true := by
  simp only [D7_0, EFLTable.Tab.all, k7_0_0, k7_0_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
