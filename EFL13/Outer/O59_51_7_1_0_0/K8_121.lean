module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_121
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_121_0 : D8_121_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_121_1 : D8_121_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_121_2 : D8_121_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_121_3 : D8_121_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_121 : D8_121.all EFLTable.quickFinal = true := by
  simp only [D8_121, EFLTable.Tab.all, k8_121_0, k8_121_1, k8_121_2, k8_121_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
