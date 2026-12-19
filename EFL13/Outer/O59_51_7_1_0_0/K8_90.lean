module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_90
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_90_0 : D8_90_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_90_1 : D8_90_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_90_2 : D8_90_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_90_3 : D8_90_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_90 : D8_90.all EFLTable.quickFinal = true := by
  simp only [D8_90, EFLTable.Tab.all, k8_90_0, k8_90_1, k8_90_2, k8_90_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
