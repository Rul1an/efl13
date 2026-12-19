module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_56
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_56_0 : D7_56_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_56_1 : D7_56_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_56 : D7_56.all EFLTable.quickFinal = true := by
  simp only [D7_56, EFLTable.Tab.all, k7_56_0, k7_56_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
