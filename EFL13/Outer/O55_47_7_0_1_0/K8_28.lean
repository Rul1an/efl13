module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_28
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_28_0 : D8_28_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_28_1 : D8_28_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_28_2 : D8_28_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_28_3 : D8_28_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_28 : D8_28.all EFLTable.quickFinal = true := by
  simp only [D8_28, EFLTable.Tab.all, k8_28_0, k8_28_1, k8_28_2, k8_28_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
