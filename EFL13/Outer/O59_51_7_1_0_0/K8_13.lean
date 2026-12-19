module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_13
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_13_0 : D8_13_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_13_1 : D8_13_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_13_2 : D8_13_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_13_3 : D8_13_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_13 : D8_13.all EFLTable.quickFinal = true := by
  simp only [D8_13, EFLTable.Tab.all, k8_13_0, k8_13_1, k8_13_2, k8_13_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
