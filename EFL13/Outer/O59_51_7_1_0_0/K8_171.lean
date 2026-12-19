module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_171
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_171_0 : D8_171_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_171_1 : D8_171_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_171_2 : D8_171_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_171_3 : D8_171_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_171 : D8_171.all EFLTable.quickFinal = true := by
  simp only [D8_171, EFLTable.Tab.all, k8_171_0, k8_171_1, k8_171_2, k8_171_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
