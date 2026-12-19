module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_255
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_255_0 : D8_255_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_255_1 : D8_255_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_255_2 : D8_255_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_255_3 : D8_255_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_255 : D8_255.all EFLTable.quickFinal = true := by
  simp only [D8_255, EFLTable.Tab.all, k8_255_0, k8_255_1, k8_255_2, k8_255_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
