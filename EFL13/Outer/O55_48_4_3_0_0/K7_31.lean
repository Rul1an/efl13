module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_31
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_31_0 : D7_31_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_31_1 : D7_31_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_31 : D7_31.all EFLTable.quickFinal = true := by
  simp only [D7_31, EFLTable.Tab.all, k7_31_0, k7_31_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
