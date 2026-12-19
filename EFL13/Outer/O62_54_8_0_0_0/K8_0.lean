module
public import EFL13.Outer.Small
public import EFL13.Outer.O62_54_8_0_0_0.D8_0
@[expose] public section
namespace EFLOuter.O62_54_8_0_0_0

theorem k8_0_0 : D8_0_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_0_1 : D8_0_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k8_0 : D8_0.all EFLTable.quickFinal = true := by
  simp only [D8_0, EFLTable.Tab.all, k8_0_0, k8_0_1, Bool.and_self]

end EFLOuter.O62_54_8_0_0_0
