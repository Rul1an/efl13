module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_91
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_91_0 : D8_91_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_91_1 : D8_91_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_91_2 : D8_91_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_91_3 : D8_91_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_91 : D8_91.all EFLTable.quickFinal = true := by
  simp only [D8_91, EFLTable.Tab.all, k8_91_0, k8_91_1, k8_91_2, k8_91_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
