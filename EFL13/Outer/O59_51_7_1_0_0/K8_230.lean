module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_230
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_230_0 : D8_230_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_230_1 : D8_230_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_230_2 : D8_230_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_230_3 : D8_230_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_230 : D8_230.all EFLTable.quickFinal = true := by
  simp only [D8_230, EFLTable.Tab.all, k8_230_0, k8_230_1, k8_230_2, k8_230_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
