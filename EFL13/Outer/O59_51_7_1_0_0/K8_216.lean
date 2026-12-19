module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_216
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_216_0 : D8_216_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_216_1 : D8_216_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_216_2 : D8_216_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_216_3 : D8_216_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_216 : D8_216.all EFLTable.quickFinal = true := by
  simp only [D8_216, EFLTable.Tab.all, k8_216_0, k8_216_1, k8_216_2, k8_216_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
