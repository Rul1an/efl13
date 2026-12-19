module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_31
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_31_0 : D8_31_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_31_1 : D8_31_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_31_2 : D8_31_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_31_3 : D8_31_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_31 : D8_31.all EFLTable.quickFinal = true := by
  simp only [D8_31, EFLTable.Tab.all, k8_31_0, k8_31_1, k8_31_2, k8_31_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
