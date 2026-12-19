module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_185
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_185_0 : D8_185_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_185_1 : D8_185_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_185_2 : D8_185_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_185_3 : D8_185_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_185 : D8_185.all EFLTable.quickFinal = true := by
  simp only [D8_185, EFLTable.Tab.all, k8_185_0, k8_185_1, k8_185_2, k8_185_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
