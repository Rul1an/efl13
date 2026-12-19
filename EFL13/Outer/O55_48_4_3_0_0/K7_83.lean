module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_83
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_83_0 : D7_83_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_83_1 : D7_83_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_83 : D7_83.all EFLTable.quickFinal = true := by
  simp only [D7_83, EFLTable.Tab.all, k7_83_0, k7_83_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
