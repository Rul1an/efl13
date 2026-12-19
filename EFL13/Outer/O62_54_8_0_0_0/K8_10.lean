module
public import EFL13.Outer.Small
public import EFL13.Outer.O62_54_8_0_0_0.D8_10
@[expose] public section
namespace EFLOuter.O62_54_8_0_0_0

theorem k8_10_0 : D8_10_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_10_1 : D8_10_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_10 : D8_10.all EFLTable.quickFinal = true := by
  simp only [D8_10, EFLTable.Tab.all, k8_10_0, k8_10_1, Bool.and_self]

end EFLOuter.O62_54_8_0_0_0
