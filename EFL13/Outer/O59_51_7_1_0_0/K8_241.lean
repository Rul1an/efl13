module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_241
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_241_0 : D8_241_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_241_1 : D8_241_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_241_2 : D8_241_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_241_3 : D8_241_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_241 : D8_241.all EFLTable.quickFinal = true := by
  simp only [D8_241, EFLTable.Tab.all, k8_241_0, k8_241_1, k8_241_2, k8_241_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
