module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_101
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_101_0 : D8_101_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_101_1 : D8_101_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_101_2 : D8_101_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_101_3 : D8_101_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_101 : D8_101.all EFLTable.quickFinal = true := by
  simp only [D8_101, EFLTable.Tab.all, k8_101_0, k8_101_1, k8_101_2, k8_101_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
