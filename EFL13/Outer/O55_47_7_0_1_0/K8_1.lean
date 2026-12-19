module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_1
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_1_0 : D8_1_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_1_1 : D8_1_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_1_2 : D8_1_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_1_3 : D8_1_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_1 : D8_1.all EFLTable.quickFinal = true := by
  simp only [D8_1, EFLTable.Tab.all, k8_1_0, k8_1_1, k8_1_2, k8_1_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
