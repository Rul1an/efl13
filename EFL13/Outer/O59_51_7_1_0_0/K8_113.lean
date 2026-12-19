module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_113
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_113_0 : D8_113_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_113_1 : D8_113_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_113_2 : D8_113_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_113_3 : D8_113_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_113 : D8_113.all EFLTable.quickFinal = true := by
  simp only [D8_113, EFLTable.Tab.all, k8_113_0, k8_113_1, k8_113_2, k8_113_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
