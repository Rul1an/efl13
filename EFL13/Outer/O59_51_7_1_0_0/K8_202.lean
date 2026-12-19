module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_202
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_202_0 : D8_202_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_202_1 : D8_202_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_202_2 : D8_202_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_202_3 : D8_202_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_202 : D8_202.all EFLTable.quickFinal = true := by
  simp only [D8_202, EFLTable.Tab.all, k8_202_0, k8_202_1, k8_202_2, k8_202_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
