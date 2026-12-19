module
public import EFL13.Outer.Small
public import EFL13.Outer.O56_50_4_1_1_0.D6_7
@[expose] public section
namespace EFLOuter.O56_50_4_1_1_0

theorem k6_7_0 : D6_7_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k6_7_1 : D6_7_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k6_7 : D6_7.all EFLTable.quickFinal = true := by
  simp only [D6_7, EFLTable.Tab.all, k6_7_0, k6_7_1, Bool.and_self]

end EFLOuter.O56_50_4_1_1_0
