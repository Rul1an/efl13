module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_2
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_2_0 : D8_2_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_2_1 : D8_2_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_2_2 : D8_2_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_2_3 : D8_2_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_2 : D8_2.all EFLTable.quickFinal = true := by
  simp only [D8_2, EFLTable.Tab.all, k8_2_0, k8_2_1, k8_2_2, k8_2_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
