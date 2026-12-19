module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_24
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_24_0 : D8_24_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_24_1 : D8_24_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_24_2 : D8_24_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_24_3 : D8_24_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_24 : D8_24.all EFLTable.quickFinal = true := by
  simp only [D8_24, EFLTable.Tab.all, k8_24_0, k8_24_1, k8_24_2, k8_24_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
