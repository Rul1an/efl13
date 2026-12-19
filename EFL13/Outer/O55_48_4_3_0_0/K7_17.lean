module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_17
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_17_0 : D7_17_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_17_1 : D7_17_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_17 : D7_17.all EFLTable.quickFinal = true := by
  simp only [D7_17, EFLTable.Tab.all, k7_17_0, k7_17_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
