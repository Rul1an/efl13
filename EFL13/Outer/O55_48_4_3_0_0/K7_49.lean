module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_49
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_49_0 : D7_49_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_49_1 : D7_49_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_49 : D7_49.all EFLTable.quickFinal = true := by
  simp only [D7_49, EFLTable.Tab.all, k7_49_0, k7_49_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
