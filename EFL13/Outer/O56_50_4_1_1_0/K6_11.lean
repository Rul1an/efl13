module
public import EFL13.Outer.Small
public import EFL13.Outer.O56_50_4_1_1_0.D6_11
@[expose] public section
namespace EFLOuter.O56_50_4_1_1_0

theorem k6_11_0 : D6_11_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k6_11_1 : D6_11_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k6_11 : D6_11.all EFLTable.quickFinal = true := by
  simp only [D6_11, EFLTable.Tab.all, k6_11_0, k6_11_1, Bool.and_self]

end EFLOuter.O56_50_4_1_1_0
