module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_68
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_68_0 : D8_68_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_68_1 : D8_68_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_68_2 : D8_68_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_68_3 : D8_68_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_68 : D8_68.all EFLTable.quickFinal = true := by
  simp only [D8_68, EFLTable.Tab.all, k8_68_0, k8_68_1, k8_68_2, k8_68_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
