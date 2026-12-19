module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_235
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_235_0 : D8_235_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_235_1 : D8_235_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_235_2 : D8_235_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_235_3 : D8_235_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_235 : D8_235.all EFLTable.quickFinal = true := by
  simp only [D8_235, EFLTable.Tab.all, k8_235_0, k8_235_1, k8_235_2, k8_235_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
