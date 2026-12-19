module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_112
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_112_0 : D8_112_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_112_1 : D8_112_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_112_2 : D8_112_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_112_3 : D8_112_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_112 : D8_112.all EFLTable.quickFinal = true := by
  simp only [D8_112, EFLTable.Tab.all, k8_112_0, k8_112_1, k8_112_2, k8_112_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
