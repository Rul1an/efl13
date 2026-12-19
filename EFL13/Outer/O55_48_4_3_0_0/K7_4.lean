module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_4
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_4_0 : D7_4_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_4_1 : D7_4_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_4 : D7_4.all EFLTable.quickFinal = true := by
  simp only [D7_4, EFLTable.Tab.all, k7_4_0, k7_4_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
