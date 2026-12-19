module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_130
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_130_0 : D8_130_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_130_1 : D8_130_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_130_2 : D8_130_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_130_3 : D8_130_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_130 : D8_130.all EFLTable.quickFinal = true := by
  simp only [D8_130, EFLTable.Tab.all, k8_130_0, k8_130_1, k8_130_2, k8_130_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
