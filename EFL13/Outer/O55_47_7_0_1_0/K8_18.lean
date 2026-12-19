module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_18
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_18_0 : D8_18_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_18_1 : D8_18_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_18_2 : D8_18_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_18_3 : D8_18_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_18 : D8_18.all EFLTable.quickFinal = true := by
  simp only [D8_18, EFLTable.Tab.all, k8_18_0, k8_18_1, k8_18_2, k8_18_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
