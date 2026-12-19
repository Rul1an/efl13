module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_42
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_42_0 : D8_42_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_42_1 : D8_42_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_42_2 : D8_42_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_42_3 : D8_42_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_42 : D8_42.all EFLTable.quickFinal = true := by
  simp only [D8_42, EFLTable.Tab.all, k8_42_0, k8_42_1, k8_42_2, k8_42_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
