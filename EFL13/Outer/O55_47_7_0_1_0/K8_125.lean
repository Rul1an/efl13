module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_125
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_125_0 : D8_125_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_125_1 : D8_125_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_125_2 : D8_125_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_125_3 : D8_125_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_125 : D8_125.all EFLTable.quickFinal = true := by
  simp only [D8_125, EFLTable.Tab.all, k8_125_0, k8_125_1, k8_125_2, k8_125_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
