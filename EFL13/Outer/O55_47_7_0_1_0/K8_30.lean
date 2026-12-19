module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_30
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_30_0 : D8_30_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_30_1 : D8_30_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_30_2 : D8_30_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_30_3 : D8_30_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_30 : D8_30.all EFLTable.quickFinal = true := by
  simp only [D8_30, EFLTable.Tab.all, k8_30_0, k8_30_1, k8_30_2, k8_30_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
