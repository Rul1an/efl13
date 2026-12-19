module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_103
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_103_0 : D8_103_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_103_1 : D8_103_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_103_2 : D8_103_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_103_3 : D8_103_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_103 : D8_103.all EFLTable.quickFinal = true := by
  simp only [D8_103, EFLTable.Tab.all, k8_103_0, k8_103_1, k8_103_2, k8_103_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
