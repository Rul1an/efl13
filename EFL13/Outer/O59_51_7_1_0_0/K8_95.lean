module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_95
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_95_0 : D8_95_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_95_1 : D8_95_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_95_2 : D8_95_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_95_3 : D8_95_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_95 : D8_95.all EFLTable.quickFinal = true := by
  simp only [D8_95, EFLTable.Tab.all, k8_95_0, k8_95_1, k8_95_2, k8_95_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
