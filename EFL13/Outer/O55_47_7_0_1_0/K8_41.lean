module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_41
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_41_0 : D8_41_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_41_1 : D8_41_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_41_2 : D8_41_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_41_3 : D8_41_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_41 : D8_41.all EFLTable.quickFinal = true := by
  simp only [D8_41, EFLTable.Tab.all, k8_41_0, k8_41_1, k8_41_2, k8_41_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
