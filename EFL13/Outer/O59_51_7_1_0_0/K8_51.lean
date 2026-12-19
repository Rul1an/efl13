module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_51
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_51_0 : D8_51_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_51_1 : D8_51_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_51_2 : D8_51_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_51_3 : D8_51_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_51 : D8_51.all EFLTable.quickFinal = true := by
  simp only [D8_51, EFLTable.Tab.all, k8_51_0, k8_51_1, k8_51_2, k8_51_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
