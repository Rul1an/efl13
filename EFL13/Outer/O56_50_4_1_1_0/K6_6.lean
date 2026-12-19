module
public import EFL13.Outer.Small
public import EFL13.Outer.O56_50_4_1_1_0.D6_6
@[expose] public section
namespace EFLOuter.O56_50_4_1_1_0

theorem k6_6_0 : D6_6_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k6_6_1 : D6_6_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k6_6 : D6_6.all EFLTable.quickFinal = true := by
  simp only [D6_6, EFLTable.Tab.all, k6_6_0, k6_6_1, Bool.and_self]

end EFLOuter.O56_50_4_1_1_0
