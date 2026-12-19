module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_221
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_221_0 : D8_221_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_221_1 : D8_221_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_221_2 : D8_221_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_221_3 : D8_221_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_221 : D8_221.all EFLTable.quickFinal = true := by
  simp only [D8_221, EFLTable.Tab.all, k8_221_0, k8_221_1, k8_221_2, k8_221_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
