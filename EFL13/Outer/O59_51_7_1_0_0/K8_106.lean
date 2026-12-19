module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_106
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_106_0 : D8_106_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_106_1 : D8_106_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_106_2 : D8_106_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_106_3 : D8_106_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_106 : D8_106.all EFLTable.quickFinal = true := by
  simp only [D8_106, EFLTable.Tab.all, k8_106_0, k8_106_1, k8_106_2, k8_106_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
