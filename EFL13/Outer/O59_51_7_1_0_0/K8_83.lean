module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_83
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_83_0 : D8_83_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_83_1 : D8_83_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_83_2 : D8_83_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_83_3 : D8_83_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_83 : D8_83.all EFLTable.quickFinal = true := by
  simp only [D8_83, EFLTable.Tab.all, k8_83_0, k8_83_1, k8_83_2, k8_83_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
