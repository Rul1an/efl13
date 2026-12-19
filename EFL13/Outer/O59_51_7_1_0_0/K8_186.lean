module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_186
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_186_0 : D8_186_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_186_1 : D8_186_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_186_2 : D8_186_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_186_3 : D8_186_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_186 : D8_186.all EFLTable.quickFinal = true := by
  simp only [D8_186, EFLTable.Tab.all, k8_186_0, k8_186_1, k8_186_2, k8_186_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
