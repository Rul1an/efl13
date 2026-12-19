module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_7
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_7_0 : D8_7_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_7_1 : D8_7_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_7_2 : D8_7_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_7_3 : D8_7_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_7 : D8_7.all EFLTable.quickFinal = true := by
  simp only [D8_7, EFLTable.Tab.all, k8_7_0, k8_7_1, k8_7_2, k8_7_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
