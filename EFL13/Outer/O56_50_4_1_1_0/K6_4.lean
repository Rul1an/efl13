module
public import EFL13.Outer.Small
public import EFL13.Outer.O56_50_4_1_1_0.D6_4
@[expose] public section
namespace EFLOuter.O56_50_4_1_1_0

theorem k6_4_0 : D6_4_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k6_4_1 : D6_4_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k6_4 : D6_4.all EFLTable.quickFinal = true := by
  simp only [D6_4, EFLTable.Tab.all, k6_4_0, k6_4_1, Bool.and_self]

end EFLOuter.O56_50_4_1_1_0
