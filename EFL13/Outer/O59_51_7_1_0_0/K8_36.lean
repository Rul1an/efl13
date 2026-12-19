module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_36
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_36_0 : D8_36_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_36_1 : D8_36_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_36_2 : D8_36_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_36_3 : D8_36_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_36 : D8_36.all EFLTable.quickFinal = true := by
  simp only [D8_36, EFLTable.Tab.all, k8_36_0, k8_36_1, k8_36_2, k8_36_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
