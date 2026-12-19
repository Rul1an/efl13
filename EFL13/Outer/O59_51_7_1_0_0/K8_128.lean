module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_128
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_128_0 : D8_128_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_128_1 : D8_128_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_128_2 : D8_128_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_128_3 : D8_128_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_128 : D8_128.all EFLTable.quickFinal = true := by
  simp only [D8_128, EFLTable.Tab.all, k8_128_0, k8_128_1, k8_128_2, k8_128_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
