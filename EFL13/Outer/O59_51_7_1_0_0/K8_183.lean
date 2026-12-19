module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_183
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_183_0 : D8_183_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_183_1 : D8_183_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_183_2 : D8_183_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_183_3 : D8_183_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_183 : D8_183.all EFLTable.quickFinal = true := by
  simp only [D8_183, EFLTable.Tab.all, k8_183_0, k8_183_1, k8_183_2, k8_183_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
