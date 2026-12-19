module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_100
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_100_0 : D8_100_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_100_1 : D8_100_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_100_2 : D8_100_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_100_3 : D8_100_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_100 : D8_100.all EFLTable.quickFinal = true := by
  simp only [D8_100, EFLTable.Tab.all, k8_100_0, k8_100_1, k8_100_2, k8_100_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
