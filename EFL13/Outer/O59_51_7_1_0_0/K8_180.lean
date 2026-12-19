module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_180
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_180_0 : D8_180_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_180_1 : D8_180_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_180_2 : D8_180_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_180_3 : D8_180_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_180 : D8_180.all EFLTable.quickFinal = true := by
  simp only [D8_180, EFLTable.Tab.all, k8_180_0, k8_180_1, k8_180_2, k8_180_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
