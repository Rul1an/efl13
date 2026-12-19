module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_35
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_35_0 : D8_35_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_35_1 : D8_35_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_35_2 : D8_35_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_35_3 : D8_35_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_35 : D8_35.all EFLTable.quickFinal = true := by
  simp only [D8_35, EFLTable.Tab.all, k8_35_0, k8_35_1, k8_35_2, k8_35_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
