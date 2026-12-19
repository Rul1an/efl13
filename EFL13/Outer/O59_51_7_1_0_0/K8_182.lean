module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_182
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_182_0 : D8_182_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_182_1 : D8_182_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_182_2 : D8_182_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_182_3 : D8_182_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_182 : D8_182.all EFLTable.quickFinal = true := by
  simp only [D8_182, EFLTable.Tab.all, k8_182_0, k8_182_1, k8_182_2, k8_182_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
