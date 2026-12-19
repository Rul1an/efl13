module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_104
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_104_0 : D8_104_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_104_1 : D8_104_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_104_2 : D8_104_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_104_3 : D8_104_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_104 : D8_104.all EFLTable.quickFinal = true := by
  simp only [D8_104, EFLTable.Tab.all, k8_104_0, k8_104_1, k8_104_2, k8_104_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
