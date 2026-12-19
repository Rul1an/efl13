module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_84
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_84_0 : D8_84_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_84_1 : D8_84_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_84_2 : D8_84_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_84_3 : D8_84_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_84 : D8_84.all EFLTable.quickFinal = true := by
  simp only [D8_84, EFLTable.Tab.all, k8_84_0, k8_84_1, k8_84_2, k8_84_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
