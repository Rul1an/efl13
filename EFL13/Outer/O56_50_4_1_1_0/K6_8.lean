module
public import EFL13.Outer.Small
public import EFL13.Outer.O56_50_4_1_1_0.D6_8
@[expose] public section
namespace EFLOuter.O56_50_4_1_1_0

theorem k6_8_0 : D6_8_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k6_8_1 : D6_8_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k6_8 : D6_8.all EFLTable.quickFinal = true := by
  simp only [D6_8, EFLTable.Tab.all, k6_8_0, k6_8_1, Bool.and_self]

end EFLOuter.O56_50_4_1_1_0
