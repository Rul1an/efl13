module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_20
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_20_0 : D8_20_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_20_1 : D8_20_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_20_2 : D8_20_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_20_3 : D8_20_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_20 : D8_20.all EFLTable.quickFinal = true := by
  simp only [D8_20, EFLTable.Tab.all, k8_20_0, k8_20_1, k8_20_2, k8_20_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
