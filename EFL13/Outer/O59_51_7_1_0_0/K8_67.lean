module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_67
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_67_0 : D8_67_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_67_1 : D8_67_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_67_2 : D8_67_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_67_3 : D8_67_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_67 : D8_67.all EFLTable.quickFinal = true := by
  simp only [D8_67, EFLTable.Tab.all, k8_67_0, k8_67_1, k8_67_2, k8_67_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
