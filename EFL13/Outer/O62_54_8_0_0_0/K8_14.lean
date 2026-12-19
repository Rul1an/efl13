module
public import EFL13.Outer.Small
public import EFL13.Outer.O62_54_8_0_0_0.D8_14
@[expose] public section
namespace EFLOuter.O62_54_8_0_0_0

theorem k8_14_0 : D8_14_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_14_1 : D8_14_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_14 : D8_14.all EFLTable.quickFinal = true := by
  simp only [D8_14, EFLTable.Tab.all, k8_14_0, k8_14_1, Bool.and_self]

end EFLOuter.O62_54_8_0_0_0
