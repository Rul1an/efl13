module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_86
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_86_0 : D8_86_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_86_1 : D8_86_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_86_2 : D8_86_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_86_3 : D8_86_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_86 : D8_86.all EFLTable.quickFinal = true := by
  simp only [D8_86, EFLTable.Tab.all, k8_86_0, k8_86_1, k8_86_2, k8_86_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
