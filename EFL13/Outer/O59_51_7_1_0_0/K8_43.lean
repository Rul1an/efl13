module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_43
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_43_0 : D8_43_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_43_1 : D8_43_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_43_2 : D8_43_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_43_3 : D8_43_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_43 : D8_43.all EFLTable.quickFinal = true := by
  simp only [D8_43, EFLTable.Tab.all, k8_43_0, k8_43_1, k8_43_2, k8_43_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
