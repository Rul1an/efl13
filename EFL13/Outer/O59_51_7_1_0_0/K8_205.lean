module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_205
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_205_0 : D8_205_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_205_1 : D8_205_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_205_2 : D8_205_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_205_3 : D8_205_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_205 : D8_205.all EFLTable.quickFinal = true := by
  simp only [D8_205, EFLTable.Tab.all, k8_205_0, k8_205_1, k8_205_2, k8_205_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
