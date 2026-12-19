module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_181
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_181_0 : D8_181_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_181_1 : D8_181_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_181_2 : D8_181_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_181_3 : D8_181_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_181 : D8_181.all EFLTable.quickFinal = true := by
  simp only [D8_181, EFLTable.Tab.all, k8_181_0, k8_181_1, k8_181_2, k8_181_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
