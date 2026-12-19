module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_44
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_44_0 : D8_44_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_44_1 : D8_44_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_44_2 : D8_44_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_44_3 : D8_44_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_44 : D8_44.all EFLTable.quickFinal = true := by
  simp only [D8_44, EFLTable.Tab.all, k8_44_0, k8_44_1, k8_44_2, k8_44_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
