module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_89
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_89_0 : D8_89_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_89_1 : D8_89_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_89_2 : D8_89_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_89_3 : D8_89_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_89 : D8_89.all EFLTable.quickFinal = true := by
  simp only [D8_89, EFLTable.Tab.all, k8_89_0, k8_89_1, k8_89_2, k8_89_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
