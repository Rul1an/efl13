module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_170
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_170_0 : D8_170_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_170_1 : D8_170_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_170_2 : D8_170_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_170_3 : D8_170_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_170 : D8_170.all EFLTable.quickFinal = true := by
  simp only [D8_170, EFLTable.Tab.all, k8_170_0, k8_170_1, k8_170_2, k8_170_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
