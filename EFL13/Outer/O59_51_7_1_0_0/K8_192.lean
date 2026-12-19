module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_192
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_192_0 : D8_192_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_192_1 : D8_192_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_192_2 : D8_192_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_192_3 : D8_192_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_192 : D8_192.all EFLTable.quickFinal = true := by
  simp only [D8_192, EFLTable.Tab.all, k8_192_0, k8_192_1, k8_192_2, k8_192_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
