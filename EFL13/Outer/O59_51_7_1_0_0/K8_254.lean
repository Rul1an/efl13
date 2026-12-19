module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_254
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_254_0 : D8_254_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_254_1 : D8_254_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_254_2 : D8_254_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_254_3 : D8_254_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_254 : D8_254.all EFLTable.quickFinal = true := by
  simp only [D8_254, EFLTable.Tab.all, k8_254_0, k8_254_1, k8_254_2, k8_254_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
