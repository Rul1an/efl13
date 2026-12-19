module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_8
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_8_0 : D8_8_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_8_1 : D8_8_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_8_2 : D8_8_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_8_3 : D8_8_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_8 : D8_8.all EFLTable.quickFinal = true := by
  simp only [D8_8, EFLTable.Tab.all, k8_8_0, k8_8_1, k8_8_2, k8_8_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
