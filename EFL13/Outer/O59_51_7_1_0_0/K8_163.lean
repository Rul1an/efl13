module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_163
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_163_0 : D8_163_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_163_1 : D8_163_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_163_2 : D8_163_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_163_3 : D8_163_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_163 : D8_163.all EFLTable.quickFinal = true := by
  simp only [D8_163, EFLTable.Tab.all, k8_163_0, k8_163_1, k8_163_2, k8_163_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
