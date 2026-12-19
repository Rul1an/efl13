module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_61
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_61_0 : D8_61_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_61_1 : D8_61_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_61_2 : D8_61_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_61_3 : D8_61_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_61 : D8_61.all EFLTable.quickFinal = true := by
  simp only [D8_61, EFLTable.Tab.all, k8_61_0, k8_61_1, k8_61_2, k8_61_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
