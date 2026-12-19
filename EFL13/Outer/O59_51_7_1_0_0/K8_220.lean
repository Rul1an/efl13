module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_220
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_220_0 : D8_220_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_220_1 : D8_220_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_220_2 : D8_220_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_220_3 : D8_220_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_220 : D8_220.all EFLTable.quickFinal = true := by
  simp only [D8_220, EFLTable.Tab.all, k8_220_0, k8_220_1, k8_220_2, k8_220_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
