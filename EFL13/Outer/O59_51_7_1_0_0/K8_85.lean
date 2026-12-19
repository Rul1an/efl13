module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_85
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_85_0 : D8_85_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_85_1 : D8_85_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_85_2 : D8_85_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_85_3 : D8_85_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_85 : D8_85.all EFLTable.quickFinal = true := by
  simp only [D8_85, EFLTable.Tab.all, k8_85_0, k8_85_1, k8_85_2, k8_85_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
