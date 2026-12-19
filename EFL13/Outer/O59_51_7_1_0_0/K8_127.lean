module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_127
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_127_0 : D8_127_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_127_1 : D8_127_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_127_2 : D8_127_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_127_3 : D8_127_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_127 : D8_127.all EFLTable.quickFinal = true := by
  simp only [D8_127, EFLTable.Tab.all, k8_127_0, k8_127_1, k8_127_2, k8_127_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
