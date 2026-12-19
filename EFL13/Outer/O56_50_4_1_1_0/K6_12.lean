module
public import EFL13.Outer.Small
public import EFL13.Outer.O56_50_4_1_1_0.D6_12
@[expose] public section
namespace EFLOuter.O56_50_4_1_1_0

theorem k6_12_0 : D6_12_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k6_12_1 : D6_12_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k6_12 : D6_12.all EFLTable.quickFinal = true := by
  simp only [D6_12, EFLTable.Tab.all, k6_12_0, k6_12_1, Bool.and_self]

end EFLOuter.O56_50_4_1_1_0
