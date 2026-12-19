module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_59
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_59_0 : D8_59_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_59_1 : D8_59_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_59_2 : D8_59_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_59_3 : D8_59_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_59 : D8_59.all EFLTable.quickFinal = true := by
  simp only [D8_59, EFLTable.Tab.all, k8_59_0, k8_59_1, k8_59_2, k8_59_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
