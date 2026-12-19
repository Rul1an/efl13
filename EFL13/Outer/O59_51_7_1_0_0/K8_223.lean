module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_223
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_223_0 : D8_223_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_223_1 : D8_223_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_223_2 : D8_223_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_223_3 : D8_223_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_223 : D8_223.all EFLTable.quickFinal = true := by
  simp only [D8_223, EFLTable.Tab.all, k8_223_0, k8_223_1, k8_223_2, k8_223_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
