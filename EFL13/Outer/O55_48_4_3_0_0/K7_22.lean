module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_22
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_22_0 : D7_22_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_22_1 : D7_22_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_22 : D7_22.all EFLTable.quickFinal = true := by
  simp only [D7_22, EFLTable.Tab.all, k7_22_0, k7_22_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
