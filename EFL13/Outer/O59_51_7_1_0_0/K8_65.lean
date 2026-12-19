module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_65
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_65_0 : D8_65_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_65_1 : D8_65_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_65_2 : D8_65_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_65_3 : D8_65_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_65 : D8_65.all EFLTable.quickFinal = true := by
  simp only [D8_65, EFLTable.Tab.all, k8_65_0, k8_65_1, k8_65_2, k8_65_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
