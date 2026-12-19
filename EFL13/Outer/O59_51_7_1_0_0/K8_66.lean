module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_66
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_66_0 : D8_66_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_66_1 : D8_66_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_66_2 : D8_66_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_66_3 : D8_66_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_66 : D8_66.all EFLTable.quickFinal = true := by
  simp only [D8_66, EFLTable.Tab.all, k8_66_0, k8_66_1, k8_66_2, k8_66_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
