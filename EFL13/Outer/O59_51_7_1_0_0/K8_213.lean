module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_213
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_213_0 : D8_213_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_213_1 : D8_213_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_213_2 : D8_213_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_213_3 : D8_213_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_213 : D8_213.all EFLTable.quickFinal = true := by
  simp only [D8_213, EFLTable.Tab.all, k8_213_0, k8_213_1, k8_213_2, k8_213_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
