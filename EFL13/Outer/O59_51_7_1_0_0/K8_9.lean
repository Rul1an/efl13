module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_9
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_9_0 : D8_9_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_9_1 : D8_9_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_9_2 : D8_9_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_9_3 : D8_9_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_9 : D8_9.all EFLTable.quickFinal = true := by
  simp only [D8_9, EFLTable.Tab.all, k8_9_0, k8_9_1, k8_9_2, k8_9_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
