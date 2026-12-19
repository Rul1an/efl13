module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_94
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_94_0 : D8_94_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_94_1 : D8_94_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_94_2 : D8_94_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_94_3 : D8_94_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_94 : D8_94.all EFLTable.quickFinal = true := by
  simp only [D8_94, EFLTable.Tab.all, k8_94_0, k8_94_1, k8_94_2, k8_94_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
