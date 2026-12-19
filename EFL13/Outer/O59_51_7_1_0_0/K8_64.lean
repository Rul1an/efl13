module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_64
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_64_0 : D8_64_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_64_1 : D8_64_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_64_2 : D8_64_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_64_3 : D8_64_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_64 : D8_64.all EFLTable.quickFinal = true := by
  simp only [D8_64, EFLTable.Tab.all, k8_64_0, k8_64_1, k8_64_2, k8_64_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
