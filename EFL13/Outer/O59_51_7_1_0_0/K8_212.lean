module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_212
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_212_0 : D8_212_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_212_1 : D8_212_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_212_2 : D8_212_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_212_3 : D8_212_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_212 : D8_212.all EFLTable.quickFinal = true := by
  simp only [D8_212, EFLTable.Tab.all, k8_212_0, k8_212_1, k8_212_2, k8_212_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
