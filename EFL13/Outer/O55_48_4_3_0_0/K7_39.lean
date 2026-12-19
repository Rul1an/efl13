module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_39
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_39_0 : D7_39_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_39_1 : D7_39_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_39 : D7_39.all EFLTable.quickFinal = true := by
  simp only [D7_39, EFLTable.Tab.all, k7_39_0, k7_39_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
