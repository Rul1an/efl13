module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_73
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_73_0 : D8_73_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_73_1 : D8_73_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_73_2 : D8_73_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_73_3 : D8_73_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_73 : D8_73.all EFLTable.quickFinal = true := by
  simp only [D8_73, EFLTable.Tab.all, k8_73_0, k8_73_1, k8_73_2, k8_73_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
