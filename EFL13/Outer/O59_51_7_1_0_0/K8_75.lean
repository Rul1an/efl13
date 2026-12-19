module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_75
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_75_0 : D8_75_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_75_1 : D8_75_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_75_2 : D8_75_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_75_3 : D8_75_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_75 : D8_75.all EFLTable.quickFinal = true := by
  simp only [D8_75, EFLTable.Tab.all, k8_75_0, k8_75_1, k8_75_2, k8_75_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
