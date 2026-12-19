module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_142
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_142_0 : D8_142_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_142_1 : D8_142_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_142_2 : D8_142_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_142_3 : D8_142_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_142 : D8_142.all EFLTable.quickFinal = true := by
  simp only [D8_142, EFLTable.Tab.all, k8_142_0, k8_142_1, k8_142_2, k8_142_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
