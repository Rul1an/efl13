module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_55
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_55_0 : D8_55_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_55_1 : D8_55_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_55_2 : D8_55_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_55_3 : D8_55_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_55 : D8_55.all EFLTable.quickFinal = true := by
  simp only [D8_55, EFLTable.Tab.all, k8_55_0, k8_55_1, k8_55_2, k8_55_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
