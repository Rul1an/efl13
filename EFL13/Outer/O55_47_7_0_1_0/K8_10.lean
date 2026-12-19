module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_10
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_10_0 : D8_10_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_10_1 : D8_10_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_10_2 : D8_10_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_10_3 : D8_10_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_10 : D8_10.all EFLTable.quickFinal = true := by
  simp only [D8_10, EFLTable.Tab.all, k8_10_0, k8_10_1, k8_10_2, k8_10_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
