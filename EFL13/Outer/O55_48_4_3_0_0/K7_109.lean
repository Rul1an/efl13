module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_109
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_109_0 : D7_109_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_109_1 : D7_109_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_109 : D7_109.all EFLTable.quickFinal = true := by
  simp only [D7_109, EFLTable.Tab.all, k7_109_0, k7_109_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
