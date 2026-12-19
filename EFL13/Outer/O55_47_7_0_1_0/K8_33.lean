module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_33
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_33_0 : D8_33_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_33_1 : D8_33_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_33_2 : D8_33_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_33_3 : D8_33_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_33 : D8_33.all EFLTable.quickFinal = true := by
  simp only [D8_33, EFLTable.Tab.all, k8_33_0, k8_33_1, k8_33_2, k8_33_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
