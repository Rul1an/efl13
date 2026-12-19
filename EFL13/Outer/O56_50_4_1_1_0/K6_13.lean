module
public import EFL13.Outer.Small
public import EFL13.Outer.O56_50_4_1_1_0.D6_13
@[expose] public section
namespace EFLOuter.O56_50_4_1_1_0

theorem k6_13_0 : D6_13_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k6_13_1 : D6_13_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k6_13 : D6_13.all EFLTable.quickFinal = true := by
  simp only [D6_13, EFLTable.Tab.all, k6_13_0, k6_13_1, Bool.and_self]

end EFLOuter.O56_50_4_1_1_0
