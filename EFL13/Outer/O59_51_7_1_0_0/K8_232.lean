module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_232
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_232_0 : D8_232_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_232_1 : D8_232_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_232_2 : D8_232_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_232_3 : D8_232_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_232 : D8_232.all EFLTable.quickFinal = true := by
  simp only [D8_232, EFLTable.Tab.all, k8_232_0, k8_232_1, k8_232_2, k8_232_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
