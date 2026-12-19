module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_135
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_135_0 : D8_135_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_135_1 : D8_135_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_135_2 : D8_135_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_135_3 : D8_135_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_135 : D8_135.all EFLTable.quickFinal = true := by
  simp only [D8_135, EFLTable.Tab.all, k8_135_0, k8_135_1, k8_135_2, k8_135_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
