module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_206
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_206_0 : D8_206_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_206_1 : D8_206_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_206_2 : D8_206_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_206_3 : D8_206_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_206 : D8_206.all EFLTable.quickFinal = true := by
  simp only [D8_206, EFLTable.Tab.all, k8_206_0, k8_206_1, k8_206_2, k8_206_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
