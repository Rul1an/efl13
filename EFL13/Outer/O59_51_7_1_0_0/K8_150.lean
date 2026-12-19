module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_150
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_150_0 : D8_150_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_150_1 : D8_150_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_150_2 : D8_150_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_150_3 : D8_150_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_150 : D8_150.all EFLTable.quickFinal = true := by
  simp only [D8_150, EFLTable.Tab.all, k8_150_0, k8_150_1, k8_150_2, k8_150_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
