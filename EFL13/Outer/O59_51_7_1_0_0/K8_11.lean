module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_11
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_11_0 : D8_11_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_11_1 : D8_11_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_11_2 : D8_11_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_11_3 : D8_11_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_11 : D8_11.all EFLTable.quickFinal = true := by
  simp only [D8_11, EFLTable.Tab.all, k8_11_0, k8_11_1, k8_11_2, k8_11_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
