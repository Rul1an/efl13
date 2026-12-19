module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_166
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_166_0 : D8_166_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_166_1 : D8_166_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_166_2 : D8_166_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_166_3 : D8_166_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_166 : D8_166.all EFLTable.quickFinal = true := by
  simp only [D8_166, EFLTable.Tab.all, k8_166_0, k8_166_1, k8_166_2, k8_166_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
