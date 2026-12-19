module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_210
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_210_0 : D8_210_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_210_1 : D8_210_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_210_2 : D8_210_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_210_3 : D8_210_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_210 : D8_210.all EFLTable.quickFinal = true := by
  simp only [D8_210, EFLTable.Tab.all, k8_210_0, k8_210_1, k8_210_2, k8_210_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
