module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_204
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_204_0 : D8_204_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_204_1 : D8_204_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_204_2 : D8_204_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_204_3 : D8_204_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_204 : D8_204.all EFLTable.quickFinal = true := by
  simp only [D8_204, EFLTable.Tab.all, k8_204_0, k8_204_1, k8_204_2, k8_204_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
