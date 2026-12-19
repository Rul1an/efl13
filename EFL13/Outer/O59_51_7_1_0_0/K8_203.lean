module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_203
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_203_0 : D8_203_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_203_1 : D8_203_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_203_2 : D8_203_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_203_3 : D8_203_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_203 : D8_203.all EFLTable.quickFinal = true := by
  simp only [D8_203, EFLTable.Tab.all, k8_203_0, k8_203_1, k8_203_2, k8_203_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
