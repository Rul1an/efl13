module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_26
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_26_0 : D8_26_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_26_1 : D8_26_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_26_2 : D8_26_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_26_3 : D8_26_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_26 : D8_26.all EFLTable.quickFinal = true := by
  simp only [D8_26, EFLTable.Tab.all, k8_26_0, k8_26_1, k8_26_2, k8_26_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
