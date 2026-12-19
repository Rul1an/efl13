module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_175
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_175_0 : D8_175_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_175_1 : D8_175_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_175_2 : D8_175_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_175_3 : D8_175_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_175 : D8_175.all EFLTable.quickFinal = true := by
  simp only [D8_175, EFLTable.Tab.all, k8_175_0, k8_175_1, k8_175_2, k8_175_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
