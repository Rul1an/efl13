module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_16
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_16_0 : D8_16_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_16_1 : D8_16_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_16_2 : D8_16_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_16_3 : D8_16_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_16 : D8_16.all EFLTable.quickFinal = true := by
  simp only [D8_16, EFLTable.Tab.all, k8_16_0, k8_16_1, k8_16_2, k8_16_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
