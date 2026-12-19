module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_132
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_132_0 : D8_132_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_132_1 : D8_132_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_132_2 : D8_132_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_132_3 : D8_132_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_132 : D8_132.all EFLTable.quickFinal = true := by
  simp only [D8_132, EFLTable.Tab.all, k8_132_0, k8_132_1, k8_132_2, k8_132_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
