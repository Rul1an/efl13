module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_3
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_3_0 : D8_3_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_3_1 : D8_3_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_3_2 : D8_3_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_3_3 : D8_3_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_3 : D8_3.all EFLTable.quickFinal = true := by
  simp only [D8_3, EFLTable.Tab.all, k8_3_0, k8_3_1, k8_3_2, k8_3_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
