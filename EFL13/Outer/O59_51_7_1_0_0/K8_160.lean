module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_160
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_160_0 : D8_160_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_160_1 : D8_160_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_160_2 : D8_160_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_160_3 : D8_160_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_160 : D8_160.all EFLTable.quickFinal = true := by
  simp only [D8_160, EFLTable.Tab.all, k8_160_0, k8_160_1, k8_160_2, k8_160_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
