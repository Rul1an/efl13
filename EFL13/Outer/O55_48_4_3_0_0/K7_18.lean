module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_18
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_18_0 : D7_18_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_18_1 : D7_18_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_18 : D7_18.all EFLTable.quickFinal = true := by
  simp only [D7_18, EFLTable.Tab.all, k7_18_0, k7_18_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
