module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_169
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_169_0 : D8_169_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_169_1 : D8_169_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_169_2 : D8_169_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_169_3 : D8_169_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_169 : D8_169.all EFLTable.quickFinal = true := by
  simp only [D8_169, EFLTable.Tab.all, k8_169_0, k8_169_1, k8_169_2, k8_169_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
