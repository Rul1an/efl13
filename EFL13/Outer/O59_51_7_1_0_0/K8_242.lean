module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_242
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_242_0 : D8_242_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_242_1 : D8_242_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_242_2 : D8_242_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_242_3 : D8_242_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_242 : D8_242.all EFLTable.quickFinal = true := by
  simp only [D8_242, EFLTable.Tab.all, k8_242_0, k8_242_1, k8_242_2, k8_242_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
