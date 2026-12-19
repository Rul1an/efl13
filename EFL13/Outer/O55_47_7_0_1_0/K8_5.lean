module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_5
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_5_0 : D8_5_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_5_1 : D8_5_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_5_2 : D8_5_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_5_3 : D8_5_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_5 : D8_5.all EFLTable.quickFinal = true := by
  simp only [D8_5, EFLTable.Tab.all, k8_5_0, k8_5_1, k8_5_2, k8_5_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
