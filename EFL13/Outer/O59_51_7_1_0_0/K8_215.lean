module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_215
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_215_0 : D8_215_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_215_1 : D8_215_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_215_2 : D8_215_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_215_3 : D8_215_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_215 : D8_215.all EFLTable.quickFinal = true := by
  simp only [D8_215, EFLTable.Tab.all, k8_215_0, k8_215_1, k8_215_2, k8_215_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
