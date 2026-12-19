module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_80
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_80_0 : D8_80_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_80_1 : D8_80_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_80_2 : D8_80_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_80_3 : D8_80_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_80 : D8_80.all EFLTable.quickFinal = true := by
  simp only [D8_80, EFLTable.Tab.all, k8_80_0, k8_80_1, k8_80_2, k8_80_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
