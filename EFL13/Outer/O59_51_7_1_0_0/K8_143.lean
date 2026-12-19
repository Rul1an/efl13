module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_143
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_143_0 : D8_143_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_143_1 : D8_143_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_143_2 : D8_143_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_143_3 : D8_143_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_143 : D8_143.all EFLTable.quickFinal = true := by
  simp only [D8_143, EFLTable.Tab.all, k8_143_0, k8_143_1, k8_143_2, k8_143_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
