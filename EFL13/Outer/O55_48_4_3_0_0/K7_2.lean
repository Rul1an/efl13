module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_2
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_2_0 : D7_2_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_2_1 : D7_2_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_2 : D7_2.all EFLTable.quickFinal = true := by
  simp only [D7_2, EFLTable.Tab.all, k7_2_0, k7_2_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
