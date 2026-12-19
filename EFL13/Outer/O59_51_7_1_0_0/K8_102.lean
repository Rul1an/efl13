module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_102
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_102_0 : D8_102_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_102_1 : D8_102_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_102_2 : D8_102_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_102_3 : D8_102_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_102 : D8_102.all EFLTable.quickFinal = true := by
  simp only [D8_102, EFLTable.Tab.all, k8_102_0, k8_102_1, k8_102_2, k8_102_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
