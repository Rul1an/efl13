module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_71
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_71_0 : D8_71_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_71_1 : D8_71_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_71_2 : D8_71_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_71_3 : D8_71_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_71 : D8_71.all EFLTable.quickFinal = true := by
  simp only [D8_71, EFLTable.Tab.all, k8_71_0, k8_71_1, k8_71_2, k8_71_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
