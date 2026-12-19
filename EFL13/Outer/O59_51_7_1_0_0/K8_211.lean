module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_211
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_211_0 : D8_211_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_211_1 : D8_211_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_211_2 : D8_211_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_211_3 : D8_211_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_211 : D8_211.all EFLTable.quickFinal = true := by
  simp only [D8_211, EFLTable.Tab.all, k8_211_0, k8_211_1, k8_211_2, k8_211_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
