module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_120
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_120_0 : D8_120_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_120_1 : D8_120_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_120_2 : D8_120_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_120_3 : D8_120_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_120 : D8_120.all EFLTable.quickFinal = true := by
  simp only [D8_120, EFLTable.Tab.all, k8_120_0, k8_120_1, k8_120_2, k8_120_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
