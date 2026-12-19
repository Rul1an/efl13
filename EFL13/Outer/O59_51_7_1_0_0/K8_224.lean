module
public import EFL13.Outer.Small
public import EFL13.Outer.O59_51_7_1_0_0.D8_224
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k8_224_0 : D8_224_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_224_1 : D8_224_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_224_2 : D8_224_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_224_3 : D8_224_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_224 : D8_224.all EFLTable.quickFinal = true := by
  simp only [D8_224, EFLTable.Tab.all, k8_224_0, k8_224_1, k8_224_2, k8_224_3, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
