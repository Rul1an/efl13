module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_208
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_208_0 : D8_208_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_208_1 : D8_208_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_208_2 : D8_208_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_208_3 : D8_208_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_208 : D8_208.all EFLTable.quickFinal = true := by
  simp only [D8_208, EFLTable.Tab.all, k8_208_0, k8_208_1, k8_208_2, k8_208_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
