module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_250
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_250_0 : D8_250_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_250_1 : D8_250_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_250_2 : D8_250_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_250_3 : D8_250_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_250 : D8_250.all EFLTable.quickFinal = true := by
  simp only [D8_250, EFLTable.Tab.all, k8_250_0, k8_250_1, k8_250_2, k8_250_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
