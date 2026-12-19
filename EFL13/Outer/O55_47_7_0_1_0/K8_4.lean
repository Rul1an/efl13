module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_4
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_4_0 : D8_4_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_4_1 : D8_4_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_4_2 : D8_4_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_4_3 : D8_4_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_4 : D8_4.all EFLTable.quickFinal = true := by
  simp only [D8_4, EFLTable.Tab.all, k8_4_0, k8_4_1, k8_4_2, k8_4_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
