module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_110
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_110_0 : D8_110_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_110_1 : D8_110_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_110_2 : D8_110_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_110_3 : D8_110_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_110 : D8_110.all EFLTable.quickFinal = true := by
  simp only [D8_110, EFLTable.Tab.all, k8_110_0, k8_110_1, k8_110_2, k8_110_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
