module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_191
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_191_0 : D8_191_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_191_1 : D8_191_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_191_2 : D8_191_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_191_3 : D8_191_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_191 : D8_191.all EFLTable.quickFinal = true := by
  simp only [D8_191, EFLTable.Tab.all, k8_191_0, k8_191_1, k8_191_2, k8_191_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
