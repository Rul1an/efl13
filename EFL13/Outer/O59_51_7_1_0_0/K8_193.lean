module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_193
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_193_0 : D8_193_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_193_1 : D8_193_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_193_2 : D8_193_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_193_3 : D8_193_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_193 : D8_193.all EFLTable.quickFinal = true := by
  simp only [D8_193, EFLTable.Tab.all, k8_193_0, k8_193_1, k8_193_2, k8_193_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
