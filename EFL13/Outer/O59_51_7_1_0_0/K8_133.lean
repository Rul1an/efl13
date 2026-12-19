module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_133
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_133_0 : D8_133_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_133_1 : D8_133_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_133_2 : D8_133_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_133_3 : D8_133_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_133 : D8_133.all EFLTable.quickFinal = true := by
  simp only [D8_133, EFLTable.Tab.all, k8_133_0, k8_133_1, k8_133_2, k8_133_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
