module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_48_4_3_0_0.D7_126
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k7_126_0 : D7_126_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_126_1 : D7_126_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k7_126 : D7_126.all EFLTable.quickFinal = true := by
  simp only [D7_126, EFLTable.Tab.all, k7_126_0, k7_126_1, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
