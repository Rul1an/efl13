module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_200
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_200_0 : D8_200_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_200_1 : D8_200_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_200_2 : D8_200_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_200_3 : D8_200_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_200 : D8_200.all EFLTable.quickFinal = true := by
  simp only [D8_200, EFLTable.Tab.all, k8_200_0, k8_200_1, k8_200_2, k8_200_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
