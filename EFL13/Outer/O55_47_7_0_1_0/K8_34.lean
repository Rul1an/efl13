module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_34
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_34_0 : D8_34_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_34_1 : D8_34_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_34_2 : D8_34_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_34_3 : D8_34_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_34 : D8_34.all EFLTable.quickFinal = true := by
  simp only [D8_34, EFLTable.Tab.all, k8_34_0, k8_34_1, k8_34_2, k8_34_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
