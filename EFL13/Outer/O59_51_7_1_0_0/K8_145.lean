module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_145
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_145_0 : D8_145_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_145_1 : D8_145_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_145_2 : D8_145_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_145_3 : D8_145_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_145 : D8_145.all EFLTable.quickFinal = true := by
  simp only [D8_145, EFLTable.Tab.all, k8_145_0, k8_145_1, k8_145_2, k8_145_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
