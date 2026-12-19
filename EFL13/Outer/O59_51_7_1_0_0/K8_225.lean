module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_225
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_225_0 : D8_225_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_225_1 : D8_225_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_225_2 : D8_225_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_225_3 : D8_225_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_225 : D8_225.all EFLTable.quickFinal = true := by
  simp only [D8_225, EFLTable.Tab.all, k8_225_0, k8_225_1, k8_225_2, k8_225_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
