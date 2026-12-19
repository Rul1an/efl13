module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_144
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_144_0 : D8_144_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_144_1 : D8_144_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_144_2 : D8_144_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_144_3 : D8_144_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_144 : D8_144.all EFLTable.quickFinal = true := by
  simp only [D8_144, EFLTable.Tab.all, k8_144_0, k8_144_1, k8_144_2, k8_144_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
