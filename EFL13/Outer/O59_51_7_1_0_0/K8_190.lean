module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_190
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_190_0 : D8_190_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_190_1 : D8_190_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_190_2 : D8_190_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_190_3 : D8_190_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_190 : D8_190.all EFLTable.quickFinal = true := by
  simp only [D8_190, EFLTable.Tab.all, k8_190_0, k8_190_1, k8_190_2, k8_190_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
