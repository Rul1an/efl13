module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_222
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_222_0 : D8_222_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_222_1 : D8_222_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_222_2 : D8_222_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_222_3 : D8_222_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_222 : D8_222.all EFLTable.quickFinal = true := by
  simp only [D8_222, EFLTable.Tab.all, k8_222_0, k8_222_1, k8_222_2, k8_222_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
