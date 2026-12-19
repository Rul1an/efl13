module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_46
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_46_0 : D8_46_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_46_1 : D8_46_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_46_2 : D8_46_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_46_3 : D8_46_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_46 : D8_46.all EFLTable.quickFinal = true := by
  simp only [D8_46, EFLTable.Tab.all, k8_46_0, k8_46_1, k8_46_2, k8_46_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
