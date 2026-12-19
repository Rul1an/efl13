module
public import EFL13.Outer.Small
public import EFL13.Outer.O55_47_7_0_1_0.D8_62
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k8_62_0 : D8_62_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_62_1 : D8_62_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_62_2 : D8_62_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_62_3 : D8_62_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_62 : D8_62.all EFLTable.quickFinal = true := by
  simp only [D8_62, EFLTable.Tab.all, k8_62_0, k8_62_1, k8_62_2, k8_62_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
