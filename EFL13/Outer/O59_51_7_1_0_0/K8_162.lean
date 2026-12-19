module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_162
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_162_0 : D8_162_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_162_1 : D8_162_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_162_2 : D8_162_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_162_3 : D8_162_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_162 : D8_162.all EFLTable.quickFinal = true := by
  simp only [D8_162, EFLTable.Tab.all, k8_162_0, k8_162_1, k8_162_2, k8_162_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
